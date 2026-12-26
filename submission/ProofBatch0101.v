From Candidate Require Import ProofBatch0091 ProofBatch0094 ProofBatch0086 ProofBatch0098 ProofBatch0097 ProofBatch0099 ProofBatch0100 ProofBatch0089 ProofBatch0053 ProofBatch0009 ProofBatch0000 ProofBatch0034 ProofBatch0071 ProofBatch0067 ProofBatch0054 ProofBatch0016 ProofBatch0004 ProofBatch0001 ProofBatch0080 ProofBatch0007 ProofBatch0042 ProofBatch0014 ProofBatch0062 ProofBatch0005 ProofBatch0015 ProofBatch0095 ProofBatch0082 ProofBatch0084 ProofBatch0096 ProofBatch0092 ProofBatch0078 ProofBatch0047 ProofBatch0075 ProofBatch0056 ProofBatch0079 ProofBatch0058 ProofBatch0066 ProofBatch0081 ProofBatch0083 ProofBatch0063 ProofBatch0013 ProofBatch0043 ProofBatch0023 ProofBatch0036 ProofBatch0060 ProofBatch0088 ProofBatch0055 ProofBatch0024 ProofBatch0059 ProofBatch0018 ProofBatch0027 ProofBatch0019 ProofBatch0077 ProofBatch0057 ProofBatch0046 ProofBatch0026 ProofBatch0045 ProofBatch0022 ProofBatch0076 ProofBatch0003 ProofBatch0030 ProofBatch0041 ProofBatch0033 ProofBatch0012 ProofBatch0011 ProofBatch0072 ProofBatch0051 ProofBatch0044 ProofBatch0074 ProofBatch0049 ProofBatch0038 ProofBatch0006 ProofBatch0037 ProofBatch0035 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0021 ProofBatch0087 ProofBatch0010 ProofBatch0068 ProofBatch0025 ProofBatch0048 ProofBatch0031 ProofBatch0069 ProofBatch0061 ProofBatch0070 ProofBatch0028 ProofBatch0008 ProofBatch0032 ProofBatch0065 ProofBatch0073 ProofBatch0020 ProofBatch0064 ProofBatch0093.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE Require Parameters.
From Stdlib.Sorting Require Permutation.

Module Qz2500.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21dd Qz1d97 Qz207e Qz23b2 Qz2328 Qz2471 Qz23b0 Qz232d Qz2497 Qz1f5d Qz230f Qzd77 Qz12c Qzd Qz45f Qz1622 Qz1418 Qzda6 Qz200 Qz96 Qzd9f Qz26 Qzd6c Qz1ae7 Qz1e Qzfa Qz7ca Qz1d0 Qzf Qz15 Qz118b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Theorem saved_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz45f.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\gas_cell t rec i=gas_cell s rec i).
{ intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:saved_copy_clear ev rec a).
{ refine(conj Slot(conj Unt(conj (proj1 Slot) _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(saved_tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(saved_slot_apart s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & Reg & _).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & _ & _ & Links) & _).
pose proof(proj1 Xt)as(Et & _);pose proof(proj1 Stt)as Epost.
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(saved_observed s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1 Xt) Obs
(regions_to_reserved _ _ _ _ _ _ _ Reg) _ (fun i Ch=>proj2(proj2(Watch i Ch))) Saved).
destruct Layout as(ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
intros i I;destruct I as[<-|I].
- destruct(tstore_message_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Root Site Cut U P After Fr Gap Lo Live Fields Rows Fetch Call _ (or_introl eq_refl))as((_ & Rec) & _).
exact(proj1 Rec).
- refine(saved_handles s t ev msg (proj2(proj2 L)) Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(saved_handle_site s ev rec j Fr Gap Live H)as(Cls & Hand & Unt & Rx & Cell).
exact(proj2(proj2(tstore_dispatch_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items _
D M Base Root Site Cut U P After Fr Gap Lo St Fields Rows Fetch Call (conj Cls Rx) Hand Cell))).
Qed.
End Qz2500.

Module Qz2501.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz207f Qz207e Qz2328 Qz24ff Qz232d Qz2500 Qz1f5d Qz21c9 Qz1f71 Qzd77 Qzd Qz1622 Qz206 Qz203 Qzd6c Qz1ae7 Qzfa Qz7ca Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qz118b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Definition saved_tstore_left (s:S)(op:word 8):=
saved_extcopy_left s op /\w2n op<>93.

Theorem saved_after_tstore input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
saved_callers bs tx msg fence first s ->~saved_callers bs tx msg fence first(dec_clock t) ->
saved_pending s t j saved_extcopy_left ->saved_pending s t j saved_tstore_left.
Proof.
intros D start main Sys At U P Time Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(saved_frame bs tx msg fence first t(dec_clock t)eq_refl).
apply(saved_frame bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
exact(saved_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (Copy en eq_refl) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After Fields Key Kpl PL
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (saved_frame bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qz2501.

Module Qz2502.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21dd Qz21e0 Qz207e Qz23b2 Qz2328 Qz2471 Qz23b0 Qz2499 Qz232d Qz2308 Qz2233 Qzd77 Qz12c Qzd Qz1418 Qz45e Qz200 Qz96 Qzd9f Qz1bc3 Qz1ae7 Qz1cb5 Qzfa Qz7ca Qz1d0 Qz1e3 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Theorem saved_self_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
located_target s msg bs ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(Loc ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
pose proof(saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak)as W.
assert(Watch:forall i,i=72 \/i=80 ->
bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\gas_cell t rec i=gas_cell s rec i).
{ intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:saved_copy_clear ev rec a).
{ refine(conj Slot(conj Unt(conj (proj1 Slot) _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(W a D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call (or_introl Clear) Hand
(saved_slot_apart s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & Reg & _).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & _ & _ & Links) & _).
pose proof(proj1 Xt)as(Et & _);pose proof(proj1 Stt)as Epost.
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(saved_observed s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1 Xt) Obs
(regions_to_reserved _ _ _ _ _ _ _ Reg) _ (fun i Ch=>proj2(proj2(Watch i Ch))) Saved).
intros i I;destruct I as[<-|I].
- exact(proj1(proj2(proj1(selfbalance_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N (Loc ev Ev) Lo J Ix L Fetch Call _ (or_introl eq_refl))))).
- refine(saved_handles s t ev msg (proj2(proj2 L)) Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(saved_handle_site s ev rec j Fr Gap Live H)as(Cls & Hand & Unt & Rx & Cell).
assert(Clear:copy_clear ev rec (ev+n2w j)%w).
{ refine(conj Cls(conj Unt(conj Rx _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(W _ D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call (or_intror Clear) Hand Cell))).
Qed.
End Qz2502.

Module Qz2503.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz207f Qz207e Qz2328 Qz2502 Qz232d Qz2501 Qz2233 Qz1f71 Qzd77 Qzd Qz45e Qz206 Qz203 Qz1ae7 Qzfa Qz7ca Qz1d0 Qz1e3 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Definition saved_self_left (s:S)(op:word 8):=
saved_tstore_left s op /\w2n op<>71.

Theorem saved_after_self input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->located_target s msg bs ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
saved_callers bs tx msg fence first s ->~saved_callers bs tx msg fence first(dec_clock t) ->
saved_pending s t j saved_tstore_left ->saved_pending s t j saved_self_left.
Proof.
intros D start main Sys At U P Time Floor Loc Post Sep Bank Live Saved Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(saved_frame bs tx msg fence first t(dec_clock t)eq_refl).
apply(saved_frame bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(saved_self_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Loc
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (saved_frame bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qz2503.

Module Qz2504.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cd0 BBCopy Qz22ad Qz1d97 Qz207e Qz23b2 Qz2328 Qz23b0 Qz232d Qz249f Qz2310 Qz20e8 Qz22d8 Qz24a9 Qz22d9 Qz22dd Qz1f5d Qz2233 Qz1f5e Qzd77 Qzd Qz45f Qz1622 Qz45e Qzda6 Qz200 Qz96 Qzd9f Qz26 Qzd6c Qz1ae7 Qz1e Qz19b9 Qzfa Qz7ca Qz1d0 Qzf Qz15 Qza01 Qz118b Qz1847.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Theorem saved_sload_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->message_warm_order s msg ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks Warm (head & cell & dir & floor & packet & stop & G & O & BA & Low & _) After Fields Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz45f.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as Head.
destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call)as((Xt & Obs) & _).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & _ & _ & Links) & _).
pose proof(proj1 Xt)as(Et & _);pose proof(proj1 Stt)as Epost.
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(saved_observed s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1 Xt) Obs
_ _ _ Saved).
- destruct Layout as(ws & cache & items & Work & _ & _ & CacheLoc & Prefix & Sep & Rows).
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))
as(cm & target & Ptr & Cell & Slot & Lookup).
pose proof(proj2(key_facts_of_lookup s bs tx target(proj2(proj2(proj1 Ix)))Lookup))as Account.
exact(sload_dispatch_reservations input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak ws kb cache items cm target D M Base Root Site Time U P Sponge Nib (or_intror Kpl) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl Slot) Ptr Cell Account Work Prefix Sep CacheLoc Rows G Fetch Call).
- intros i I;destruct I as[<-|I].
+ exact(proj1(sload_dispatch_records input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib Kpl PL Fr Gap Align L (proj1 Ix) (Loc ev Ev) Fields Warm Marks Key Layout Fetch Call)).
+ refine(saved_handles s t ev msg (proj2(proj2 L)) Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(saved_handle_site s ev rec j Fr Gap Live H)as(Cls & Hand & Unt & Rx & Cell).
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower _
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Cls Rx Hand Cell).
- intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(saved_initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower a
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Slot (proj1 Slot) Hand
(saved_slot_apart s ev rec a _ Slot(conj Live eq_refl))).
Qed.
End Qz2504.

Module Qz2505.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz207f Qz207e Qz2328 Qz24ff Qz232d Qz21fe Qz2504 Qz2503 Qz2233 Qz2310 Qz1f5e Qz19b9 Qz1847 Qz45e Qza01 Qz1a82 Qz1f5d Qz21c9 Qz1f71 Qzd77 Qzd Qz1622 Qz206 Qz203 Qzd6c Qz1ae7 Qzfa Qz7ca Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qz118b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Definition saved_sload_left (s:S)(op:word 8):=
saved_self_left s op /\w2n op<>84.

Theorem saved_after_sload input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->message_warm_order s msg ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
saved_callers bs tx msg fence first s ->~saved_callers bs tx msg fence first(dec_clock t) ->
saved_pending s t j saved_self_left ->saved_pending s t j saved_sload_left.
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks Warm G Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(saved_frame bs tx msg fence first t(dec_clock t)eq_refl).
apply(saved_frame bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:record_storage_context en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head & cell & dir & floor & packet & stop & State & Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(saved_sload_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (Copy en eq_refl) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Sponge Nib KeyGap Loc (mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Warm Ge After Fields Key Kpl PL
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (saved_frame bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qz2505.

Module Qz2506.
Import Qzeba Qz1a6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz22d4 Qz22ad Qz1d97 Qz207e Qz23b2 Qz2328 Qz232d Qz24d0 Qz2310 Qz22d6 Qz1f5d Qz2233 Qz1f5e Qzd77 Qz12c Qzd Qz45f Qz1622 Qz45e Qzda6 Qz200 Qz96 Qzd9f Qz26 Qzd6c Qz1ae7 Qz1e Qzfa Qz7ca Qz1d0 Qzf Qz15 Qza01 Qz1847.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Theorem saved_sstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks (head & cell & dir & floor & packet & stop & G & O & BA & Low & Older) After Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz45f.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ s D Root Site)as HandlerOrigin.
assert(LocalG:beacon_state s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 G)(conj(proj1(proj2 G))(fun _ _=>eq_refl))). }
destruct(saved_store_reservations input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L (proj1 Ix) (Loc ev Ev) LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres & Et & Ct).
pose proof(proj1(sstore_dispatch_records input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L (proj1 Ix) (Loc ev Ev) LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call))as Msg.
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))
as(cm & target & Ptr & Cell & Slot & Lookup).
destruct(Loc ev Ev)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w ->
(forall i,i<=192 ->i<>168 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(located_sstore_word input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL KeyGap After O BA Low
Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows LocalG Fetch Call
_ ltac:(lia) H (conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(saved_observed s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) Stt _ (Pres Tables) _ _ Saved).
- intros a (Obs & Diff).
assert(Bound:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i & I & ->)|Hi];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- intros i I;destruct I as[<-|I];[exact Msg|].
refine(saved_handles s t ev msg (proj2(proj2 L)) Links _ i ltac:(cbn in I;lia)).
intros j H;unfold gas_cell;apply Keep.
+ rewrite Off by lia;lia.
+ intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite frame_slot_offset in Q by(pose proof(w2n_lt ev);lia);lia.
+ intros m Im A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
- intros i Choice;unfold gas_cell;apply Keep.
+ rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
+ intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(pose proof(w2n_lt ev);lia);lia.
+ intros m Im _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite frame_slot_offset in Q by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qz2506.

Module Qz2507.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21fe Qz207f Qz207e Qz1a82 Qz2328 Qz232d Qz2505 Qz2506 Qz2310 Qz1f5d Qz21c9 Qz2233 Qz1f5e Qz1f71 Qzd77 Qzd Qz1622 Qz45e Qz206 Qz203 Qzd6c Qz1ae7 Qzfa Qz7ca Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qza01 Qz1847.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Definition saved_sstore_left (s:S)(op:word 8):=
saved_sload_left s op /\w2n op<>85.

Theorem saved_after_sstore input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
saved_callers bs tx msg fence first s ->~saved_callers bs tx msg fence first(dec_clock t) ->
saved_pending s t j saved_sload_left ->saved_pending s t j saved_sstore_left.
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks G Before After Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(saved_frame bs tx msg fence first t(dec_clock t)eq_refl).
apply(saved_frame bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:record_storage_context en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head & cell & dir & floor & packet & stop & State & Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(saved_sstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (Copy en eq_refl) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Sponge Nib KeyGap Loc (mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Ge After Key Kpl PL
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (saved_frame bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qz2507.

Module Qz2508.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz207f Qz207e Qz2328 Qz2502 Qz232d Qz2501 Qz2233 Qz1f71 Qzd77 Qzd Qz45e Qz206 Qz203 Qz1ae7 Qzfa Qz7ca Qz1d0 Qz1e3 Qzf Qz15.
Import Qz2507 Qz2473 Qz23b0 Qz20d3 Qz20d2 Qz20d6 Qz20cb Qz20ce BBCopy Qz12c Qzda6 Qz200 Qz96 Qzd9f Qzfc5 Qz1e Qz13b8 Qzaf Qz1b30 Qz1b27 Qz1b20 Qz19ce Qza0 Qza1 Qz1c31 Qz1c59 Qz1210 Qz1a0 Qz1ba7 Qz1a70 Qz1f6b.
Import Qz819 Qz2ef Qzfc2 Qz489 Qz13e3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.



Definition saved_log_left (s:S)(op:word 8):=
saved_sstore_left s op /\~160<=w2n op<=164.

Theorem saved_after_log (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo j:
mapped start ->reached Qz15.entry_call start frame_iteration s ->
guest_arenas s ->log_ready s bs tx msg fence first ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
saved_callers bs tx msg fence first s ->~saved_callers bs tx msg fence first(dec_clock t) ->
saved_pending s t j saved_sstore_left ->saved_pending s t j saved_log_left.
Proof.
intros M At Arena Res Sep Bank Copy Saved Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(saved_frame bs tx msg fence first t(dec_clock t)eq_refl).
apply(saved_frame bs tx msg fence first u t End).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(selected_buffer start s en eq_refl (N.le_refl _) Bank)as Bn.
destruct(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)
as(((B & Xs) & _) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bn as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(copy_cells en ev Buf Arena (Copy en eq_refl ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word en ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned en ev)as Al.
destruct(log_meter_dispatch start en u root stack ev rec tail l (w2n op) _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St & Obs) & _).
refine(saved_observed en u ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1 St) Obs
_ _ _ (saved_frame bs tx msg fence first s en eq_refl Saved)).
3:{ intros i Choice;refine(log_slot_dispatch start en u root stack ev rec tail l (w2n op) _ _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al _ (proj2(short_saved_words ev rec i Fe Gap Choice)) Call).
unfold saved_slot;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
(* Only the table layout is frozen. No disjointness between the active
    log vector and every parked deletion array is needed here. *)
all:assert(Pen:packet_state en ev rec [])by
(split;[exact(proj1(proj1(proj2 X)))|split;[intros p r []|intros tab stride _ _ _ p r b len []]]).
all:assert(Tail:log_tail_apart en ev [])by(intros l' d c _ _ _ _ _ p r b len []).
all:pose proof(reserved_log_transfer s en bs tx msg fence first ev eq_refl (Res ev Ev))as ResE.
- intros owns O.
pose proof O as(hp & _ & _ & _ & Ptr & _ & Hi & _).
pose proof(reserved_frozen_log en ev rec [] l bs tx msg fence first hp owns Pen (proj2(proj2(proj2 X))) ResE Tail O Ptr Hi)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & Bs & Ts & Keep & _ & stop & Top & Alg & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
apply(reserved_tables_across_layout_frame en u bs tx msg fence first hp stop owns O Ptr Top Alg Span Bs Ts Dom Be).
intros old fresh warm Bl Tr W G a A;apply Keep;left;exists old,fresh,warm;auto.
- pose proof Rt as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & Top & First & _ & _ & Bl & Tr & W & Gr & _).
pose proof(reserved_frozen_log en ev rec [] l bs tx msg fence first hp P Pen (proj2(proj2(proj2 X))) ResE Tail Rt Ptr Hi)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & _ & _ & Keep & _).
intros i I;apply Keep;left;exists old,fresh,warm;refine(conj Bl(conj Tr(conj W(conj Gr _)))).
right;right;left;unfold contained_word;cbn in I;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2508.

Module Qz2509.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz1d87 Qz2241 Qz2297 Qz224e Qz2278 Qz2276 Qz21e3 Qz2290 Qz22a1 Qz223d Qz22a2 Qz1a70 Qz24be Qz24c0 Qz10bb Qzd Qzb Qz13eb Qz45e Qz200 Qz96 Qzd9f Qz1eda Qz11a8 Qz483 Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qza14 Qza0 Qz1e3 Qz1a68 Qzf Qz1197 Qz1029 Qz15 Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_reserved_dispatch input ctxt initial k main start (o t:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
target_location o ev msg bs ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f (List.map strlit ["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
preserves_reservations o x bs tx msg fence first ->preserves_reservations o z bs tx msg fence first) ->
evaluate(frame_dispatch_call,o)=(None,t) ->
Qz24be.pending_reservations o t bs pl rows n bo arr tx log builder msg fence first /\active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj2 Bo)))as X.
pose proof(proj1(proj1 X))as Stack.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame o ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->preserves_reservations o y bs tx msg fence first).
{ intros h out r Hit Eq Eval Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals o);exact(proj1 Stack)).
refine(destruct_flow h out ev (fun u=>preserves_reservations o u bs tx msg fence first) r lower
(path_mapped _ _ _ _ Map Hit) Ev Fr _ _ (preserve_reservations_frame o h _ _ _ _ _ Eq) Eval Good End).
- intros x z Mx (G & Dm & Byte & W) Pre owns Rt.
exact(runtime_tables_heap_frame x z bs tx msg fence first owns (Pre owns Rt) Dm Byte (fun key _=>f_equal (fun gs=>FLOOKUP gs key) G) W).
- intros site f args x body ls rt v z Name At Here Prev En Call Bound.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
5:{ exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound Prev). }
all:enough(Rel:relocation_step x z bs tx msg fence first)by
(intros owns Rt;exact(proj1(Rel owns (Prev owns Rt)))).
+ destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+ destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:lookup_key y bs tx (ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(key_facts_of_lookup y bs tx _ (proj2(proj2 Ty)) Mode)as(Tx & Bl).
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(alive_relocation input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty)).
+ destruct(destruct_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(lookup_indexes_data x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
assert(Mode:lookup_key c bs tx key).
{ destruct Key as[Low|Hi];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first _ Tc Low)|now left]. }
destruct(key_facts_of_lookup c bs tx _ (proj2(proj2 Tc)) Mode)as(Tx & Bl).
refine(relocation_trans x c z _ _ _ _ _ (relocation_frame x c _ _ _ _ _ eq_refl) _).
exact(account_relocation input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Tc)).
+ destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(proj2 Cov).
}
refine(simple2_pending_dispatch 255 (or_intror(or_introl eq_refl)) main start o t ev rec bs pl rows n bo arr tx log builder msg fence first
Stack Site Fetch (path_mapped _ _ _ _ Map Site) Fr Gap (executing_stack_floor o ev rec (proj1 X)) _ Run).
intros h y r Hit Eq Eval Good _;exact(Body h y r Hit Eq Eval Good).
Qed.
End Qz2509.

Module Qz250a.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d87 Qz2241 Qz22a4 Qz229e Qz227b Qz2242 Qz2246 Qz1a5b Qz21e3 Qz22a3 Qz1a70 Qz1f6b Qz24e9 Qz2509 Qz24e6 Qz24e5 Qz24e8 Qz2473 Qz24be Qz1f5d Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qz257 Qz13eb Qz37d Qz45e Qz200 Qz96 Qz1b20 Qzd9f Qz26 Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qz1e3 Qzf Qz1029 Qz15.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem destruct_reserved input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
target_location s ev msg bs ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->
pending_reservations s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
(forall p,saved_destruct_word ev rec p ->memory t p=memory s p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
pose proof(executing_stack_floor s ev rec (proj1(proj1(proj1(proj2 B)))))as Low.
assert(Last:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.map strlit ["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(preserves_reservations s x bs tx msg fence first ->preserves_reservations s z bs tx msg fence first) /\
(forall p,saved_destruct_word ev rec p ->memory z p=memory x p)).
{
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(lreach_reached _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
split.
+ intro Pre;exact(saved_emitter input ctxt initial k s y z ev rec bs tx msg fence first v D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex Packet Log Header
(preserve_reservations_trans s x y _ _ _ _ _ Pre (preserve_reservations_frame x y _ _ _ _ _ eq_refl)) Call).
+ intros p Watch.
destruct(saved_destruct_bounds ev rec p Fr Gap Watch)as(Above & Band & W & _).
destruct(proj1(proj1(Prefix _ (or_introl(or_introl eq_refl)))))as(top & _ & _ & _ & Ptr & _ & Hi & _).
refine(emitter_band_word input ctxt initial k y z ev top v p D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex Ptr Hi (or_intror (N.le_trans _ _ _ Low Above)) _ Call).
destruct Header as(Pub & Head).
destruct(saved_header s y ev rec l (saved_log_watch_owned s ev rec Fr Low Packet) Slot
(eq_trans Pub Slot) (Head l Slot))as(q & d & n0 & cap & A & V & F & G & Pos & Fit & End & Clear).
exists q,d,n0,cap;refine(conj A(conj V(conj F(conj G(conj Pos(conj Fit(conj End _))))))).
intros a0 [->| ->];apply Clear;[exact W|right].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(destruct_deletion_input input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_reserved s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(Keep & Words).
split;[exact Keep|intros p Watch].
destruct(saved_destruct_bounds ev rec p Fr Gap Watch)as(Above & Band & _);apply Words;lia.
}
destruct(destruct_reserved_dispatch input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
(fun h site f args x body ls rt v z H E N A C I R T=>proj1(Last h site f args x body ls rt v z H E N A C I R T)) Run)as(Pres & Act & Cur).
refine(conj Pres(conj Act(conj Cur _))).
exact(saved_destruct_reads input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
(fun h site f args x body ls rt v z H E N A C I R T=>proj2(Last h site f args x body ls rt v z H E N A C I R T)) Run).
Qed.
End Qz250a.

Module Qz250b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz22a9 Qz1a5b Qz20d3 Qz20d2 Qz21fe Qz207f Qz207e Qz23b2 Qz2328 Qz250a Qz2508 Qz232d Qz1f5d Qz21c9 Qz2233 Qz1f5e Qz1f71 Qzd77 Qzd Qz45e Qz200 Qz96 Qz206 Qz203 Qzd9f Qz26 Qz1bc3 Qzd6c Qz1ae7 Qz1cb5 Qz1e Qzfa Qz2ef Qz7ca Qz1d0 Qz1e3 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Theorem saved_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
located_target s msg bs ->remaining_links s tx ->head_orders msg tx s ->
log_ready s bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Marks Orders Res Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(Pres & Et & Ct & Keep).
destruct(destruct_message_records input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as((Msg & _) & _ & _ & High).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(saved_observed s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) Stt _ (Pres Tables) _ _ Saved).
- intros a ([(i & I & ->)|HiA] & Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- intros i I;destruct I as[<-|I];[exact Msg|].
refine(saved_handles s t ev msg (proj2(proj2 L)) Links _ i ltac:(cbn in I;lia)).
intros j H;apply Keep;split.
+ right;destruct H as[->| ->];auto.
+ intro Q;apply(f_equal w2n)in Q;destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i Choice;apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact(proj2(proj2(short_saved_words ev rec i Fr Gap Choice)))].
Qed.

Definition saved_destruct_left (s:S)(op:word 8):=
saved_log_left s op /\w2n op<>255.

Theorem saved_after_destruct input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->located_target s msg bs ->remaining_links s tx ->head_orders msg tx s ->
log_ready s bs tx msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
saved_callers bs tx msg fence first s ->~saved_callers bs tx msg fence first(dec_clock t) ->
saved_pending s t j saved_log_left ->saved_pending s t j saved_destruct_left.
Proof.
intros D start main Sys At U P Time Floor Loc Marks Orders Res Before After Layout Post Sep Bank Live Saved Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(saved_frame bs tx msg fence first t(dec_clock t)eq_refl).
apply(saved_frame bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(saved_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Loc (mark_links_data s en tx eq_refl eq_refl eq_refl Marks)
(orders_memory msg tx s en eq_refl Orders)
(fun e A=>reserved_log_transfer s en bs tx msg fence first e eq_refl (Res e A))
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (saved_frame bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qz250b.

Module Qz250c.
Import Base Classical.
Import words.
Import panSem.
Import SourceSemantics.
Import Qz250b Qz232d Qz274 Qz2311 Qz20af Qz1928 Qz1414 Qz1417 Qzeeb Qzeec.
Import Qz1c78 Qz1418 Qzf40 Qzf1d.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma stack_bank_filter (test:N->bool) bytes x:
List.In x (List.map N.of_nat (List.filter(fun i=>negb(test(N.of_nat i)))bytes)) ->
negb(test x)=true.
Proof.
intros M;apply List.in_map_iff in M as(i & E & Hit).
apply List.filter_In in Hit as(_ & No);now rewrite E in No.
Qed.

Local Lemma stack_bank_at x:
List.In x remaining_bank_bytes -> negb(extended_bank_byte x)=true.
Proof.
unfold remaining_bank_bytes.
exact(stack_bank_filter extended_bank_byte Qzfa.opcode_bytes x).
Qed.

Lemma launch_outside_stack_effect (op:word 8):
w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250 ->
opcode_effect_check stack_effect 3(w2w op)=true ->False.
Proof.
intros Launch Test.
assert(InBank:List.In (w2n op) remaining_bank_bytes).
{ rewrite remaining_bank_bytes_checked.
destruct Launch as[H|[H|[H|[H|[H|H]]]]];rewrite H;repeat (first [left;reflexivity|right]). }
pose proof(stack_bank_at _ InBank)as No.
unfold extended_bank_byte,swap_byte_check,placed_byte_check in No.
unfold w2w in Test;rewrite Test in No.
repeat rewrite Bool.orb_true_r in No;discriminate No.
Qed.

Lemma saved_boundary (s t:S) j:
saved_pending s t j saved_destruct_left ->cleanup_step s t j \/record_launch s t.
Proof.
intros [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
destruct Other as((((((((Filter & Accounts) & Ext) & Store) & Self) & LoadNo) & Sstore) & Logs) & Kill).
destruct Filter as(After & Bytes).
destruct After as((((B & Early & Short & _) & _) & _) & _).
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold packet_writers in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros [Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] & J)|([] & Sw)]]]]];try (cbn[jump_byte extended_swap_byte]in *;lia).
exact(launch_outside_stack_effect op Launch Test).
Qed.
End Qz250c.

Module Qz250d.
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
Import Qzeec Qz2487 Qz4d4 Qz12c Qzd Qz96 Qz136 Qzd9f Qz483 Qz11 Qz1e Qz4c7 Qzef0 Qzf0e Qz1d0 Qz980 Qzee8 Qzf Qz352.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma return_bank_frame (s t:S) ev rec:
(forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i) ->
return_bank s ev rec ->return_bank t ev rec.
Proof.
intros Keep (Fit & Side);split.
- unfold parent_push_fits,cell_nat;rewrite !Keep by(cbn;tauto);exact Fit.
- intros base cap;rewrite !Keep by(cbn;tauto);apply Side.
Qed.

Lemma push_previous (s t:S) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
w2n rec+104<=w2n ev ->return_bank s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall i,i<=80 ->gas_cell t rec i=gas_cell s rec i.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest)
Bound (Fit & Side) Width Run Flow i Small.
specialize(Side base cap B Cap);unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold gas_cell;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ unfold outside_interval;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq).
unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_previous (s t:S)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
w2n rec+104<=w2n ev ->return_bank s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i<=80 ->gas_cell t rec i=gas_cell s rec i.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Bound Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz1d0.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_previous en z ev rec _ M Fr Ev Stack Bound Bank Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_previous en z ev rec _ M Fr Ev Stack Bound Bank Width Body eq_refl).
Qed.
End Qz250d.

Module Qz250e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qz1a70 Qz2321 Qz2478 Qz2487 Qz250d Qzd77 Qz12c Qz4a2 Qz973 Qz1222 Qz1223 Qz2d9 Qz96 Qz136 Qz120a Qz120e Qz11 Qz487 Qz1212 Qz1210 Qz1e Qz1226 Qz976 Qz4a4 Qzee9 Qz49c Qz1227 Qz13fd Qz1c6a Qz1a68 Qzf Qz13fe Qz1a0 Qz122c Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Result.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).

Lemma retdata_saved (s t:S) ev rec:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
preserves_reservations s t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i).
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Ix))as(h & o & f & w & L).
pose proof(proj1 L)as Layout;pose proof Layout as(H & _ & Max & _ & _ & _ & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
enough(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ split.
- refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top o f w
Layout Hst Al Span BG TG D B _).
intros a Cell;apply Keep;exact(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
- intros i J;unfold gas_cell;apply Keep;pose proof(w2n_lt hp);rewrite frame_slot_offset by(cbn in J;lia);cbn in J;lia. }
intros a Bound.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply scratch_frame_slot_disjoint;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n heap_limit)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & _ & _ & _ & _ & Keep).
exact(Keep a (or_introl Bound) Sep).
Qed.


Theorem result_saved (s t:S) p ev rec r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
saved_exit s t ev rec bs tx msg fence first.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
pose proof(message_result_target s t p ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q M Fr Ix Zero Run Flow)as High.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(retdata_saved s u ev rec M Fr Ix Zero SetData)as(Pres & Slots).
pose proof(retdata_scratch_keep s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as Scratch.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bu:return_bank u ev rec).
{ apply(return_bank_frame s u ev rec);[|exact Bank].
intros i I;unfold gas_cell;apply Scratch.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as((Et & Ct & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(Prev:forall i,i<=80 ->gas_cell t rec i=gas_cell s rec i).
{ intros i Small;transitivity(gas_cell u rec i).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_previous u t _ ev rec r Mu Fr (proj1 Iu) Gap Bu);eassumption.
- unfold gas_cell;apply Scratch.
+ rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
+ intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
refine(conj Et(conj Ct(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|Hi] & _);[apply Prev;lia|exact(High _ (or_intror Hi))].
- intros owns Rt;refine(runtime_tables_heap_frame u t _ _ _ _ _ _ (Pres owns Rt) D B _ Keep).
intros k H;apply Keys;unfold catalog_leaf_keys;apply List.in_or_app;now right.
- intros i J;rewrite <-(Slots i J);unfold gas_cell;apply Keep.
destruct(proj1(proj1(proj2 Iu)))as(h & o & f & w & _ & _ & Max & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Max;pose proof(w2n_lt h);rewrite frame_slot_offset by(cbn in J;lia);cbn in J;lia.
- intros i H;apply Prev;lia.
Qed.
End Result.

Lemma saved_exit_trans (s u t:S) p r bs tx msg fence first:
saved_exit s u p r bs tx msg fence first ->saved_exit u t p r bs tx msg fence first ->
saved_exit s t p r bs tx msg fence first.
Proof.
intros(_ & _ & Obs & Pres & Slots & Prev)(A & C & Obs' & Pres' & Slots' & Prev').
refine(conj A(conj C(conj _(conj (preserve_reservations_trans s u t _ _ _ _ _ Pres Pres')(conj _ _))))).
- intros a H;exact(eq_trans(Obs' a H)(Obs a H)).
- intros i H;exact(eq_trans(Slots' i H)(Slots i H)).
- intros i H;exact(eq_trans(Prev' i H)(Prev i H)).
Qed.
End Qz250e.

Module Qz250f.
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
Import Qzd80 Qz1a70 Qz2478 Qz2487 Qz250e Qz250d Qzd77 Qzf11 Qzf1f Qz49b Qz12c Qzd Qz4a2 Qz1adf Qz1c13 Qzb Qzf2b Qz1223 Qz96 Qz136 Qzd9f Qzfc5 Qz120e Qz1ae7 Qz1e Qzee9 Qz49c Qz1c49 Qzeb Qz18d2 Qzd81 Qz1a68 Qzf20 Qzf Qz819 Qz6f Qz496 Qz1aeb Qze32 Qz122c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Lemma rollback_call_reserved {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i).
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).
set(R:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(All:forall owns:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning (set_locals(locals s)last) bs tx msg fence first owns /\
(forall i,List.In i [32;152;160] ->gas_cell last msg i=gas_cell s msg i)).
{ intros owns Rt.
pose proof(combine_runtime_regions s bs tx msg fence first owns R Rt L)as Rc.
destruct(owned_access_rollback en last bs tx msg fence first _ child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(runtime_tables_heap_frame s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
ltac:(right;left;left;left;split;reflexivity) ltac:(right;left;right;split;reflexivity) ltac:(right;right;split;reflexivity) Body Debit)
as(_ & Post & Keep & _).
split.
- apply(runtime_table_restriction _ _ _ _ _ _ (fun b len=>owns b len \/R b len) owns (fun _ _ O=>or_introl O)).
exact(runtime_tables_heap_frame last(set_locals(locals s)last)bs tx msg fence first _ Post eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
- intros i J;destruct Rt as(h & o & f & w & _ & _ & _ & _ & _ & FM & MF & FH & _).
unfold gas_cell;apply(Keep fence (w2n first-w2n fence) _ ltac:(right;right;split;reflexivity)).
unfold contained_word;pose proof(w2n_lt h);rewrite frame_slot_offset by(cbn in J;lia);cbn in J;lia. }
split;[intros owns Rt;exact(proj1(All owns Rt))|exact(proj2(All R L))].
Qed.

Theorem failed_arm_saved (s u t:state 64 HostMemory.HostMemory) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
saved_exit u t parent previous bs tx msg fence first.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow.
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:gas_cell c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->gas_cell c parent i=gas_cell u parent i).
{ intros i I;unfold gas_cell;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(rollback_call_reserved u a bs pl rows n bo arr tx log builder msg fence first child bound x y
M Name Fc Ru (child_message_links_frame s u child msg Mem Links) Roll (proj1(proj1(proj2 Active))))as(Ra & Sa).
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
assert(Word:forall q,scratchStart<=w2n q ->outside_refund parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
assert(Heap:forall q,w2n q+8<=scratchStart ->memory c q=memory a q).
{ intros q H;apply(failed_accounting_frame a c parent None(proj1 Ma)Act Account).
intros i I;apply scratch_frame_slot_disjoint;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Prev:forall i,i<=80 ->gas_cell c previous i=gas_cell u previous i).
{ intros i Small;unfold gas_cell;apply Word.
- rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;destruct J as[<-|[<-|[<-|[<-|[]]]]];
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i J;unfold gas_cell;apply Word.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
refine(saved_exit_trans u c t parent previous bs tx msg fence first _
(result_saved bs pl rows n bo arr tx log builder msg fence first c t failed_message_result parent previous r
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC End Flow)).
refine(conj (proj1(proj1 Ic))(conj (proj1(proj2(proj1 Ic)))(conj _(conj _(conj _ _))))).
- intros q ([(i & Small & ->)|Hi] & _);[apply Prev;lia|apply Word;[lia|]].
intros j H Eq;subst q;destruct H as[<-|[<-|[<-|[<-|[]]]]];
rewrite frame_slot_offset in Hi by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros owns Rt;exact(runtime_tables_heap_frame a c _ _ _ _ _ _ (Ra owns Rt) D B
(fun key _=>failed_accounting_key a c None key(proj1 Ma)Account) Heap).
- intros i J;rewrite <-(Sa i J);unfold gas_cell;apply Heap.
destruct(proj1(proj1(proj2 Ia)))as(h & o & f & w & _ & _ & Max & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Max;pose proof(w2n_lt h);rewrite frame_slot_offset by(cbn in J;lia);cbn in J;lia.
- intros i H;apply Prev;lia.
Qed.
End Qz250f.

Module Qz2510.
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
Import Qz2486 Qz2484 Qz206a Qz2479 Qz202f Qz1a82 Qz2478 Qz250f Qz2487 Qz250e Qz250d Qz231f Qzd77 Qz12c Qz2069 Qz96 Qzd9f Qzfc5 Qz120e Qz1ae7 Qz1e Qz121e Qz497 Qzf0e Qza0 Qzf20 Qzf Qz11ad Qz9b.
Import Qz2232 Qz21ff Qz2322 Qz2324.
Import Qz2483 Qz2480.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem failed_creation_saved (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
creation_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
finish_kept s bs tx msg fence first parent prev z.
Proof.
intros M Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink) Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed) Fail.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
pose proof(recovery_from_frame s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay
(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:joint_live bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc (or_introl eq_refl) B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_links s mid child child Safe Fc (or_introl eq_refl) msg Cells Links). }
pose proof(recovery_links s mid child parent Safe Fr (or_intror Above) msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(mapped_preserved _ _ _ _ Pre ltac:(change(mapped(state_frame en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Flag. }
refine(finish_kept_frame s bs tx msg fence first parent prev last z (eq_sym End) _).
refine(proj1(saved_failed_creation s bs tx msg fence first parent prev Low Gap Limit u last child ew result
Um Ku Cu Eu Fu Fr (proj1 Initial) _ Flow Dispatch)).
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }
destruct(failed_arm_records mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Zero View Arm Ok)as(Ky & Ry & Hy).
assert(Kx:call_records mid x tx msg).
{ pose proof(tables_room bs pl rows n bo arr tx log builder msg fence first mid (proj1(proj1(proj1 Jm))))as Room.
refine(proj1(low_return_records tx msg mid x Room (f_equal (@memaddrs _ _)X) (f_equal (@be _ _)X) _ _)).
- rewrite(f_equal (@globals _ _) X:globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros;now rewrite MemX. }
split;[|exact Ry].
refine(conj _ (conj (call_records_trans s en y tx msg (call_records_frame s en tx msg Frame)
(call_records_trans en mid y tx msg Records(call_records_trans mid x y tx msg Kx Ky))) _)).
2:{ intros a W;rewrite(Hy a W),MemX;apply Hi;
destruct Fr as(L & Roof & _);destruct W as[->|H];try rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
exact(saved_exit_trans s x y _ _ _ _ _ _ _ (saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)
(failed_arm_saved mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)).
Qed.
End Qz2510.

Module Qz2511.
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
Import Qz1a6c Qz1f69 Qzd77 Qzf1f Qz12c Qzb Qz2d7 Qz96 Qz136 Qzd9f Qz314 Qzfc5 Qz3c6 Qz120e Qz1ae7 Qz1212 Qz1e Qz1aec Qz4a4 Qz49c Qz1afd Qz1af3 Qzeb Qz1c6b Qz1d0 Qz769 Qz1c6c Qzf Qz1207 Qz6f Qz11ad Qz1af0 Qz122e Qz1aeb Qz206b Qz122c.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem saved_output_range {F}(head s u v:state 64 F) child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->
w2n child+280<=w2n parent ->
(forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log u parent P /\repayment_union_sites u P) ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->has_word u(strlit "out_size")(load_table(memory s)rec 80) ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(None,v) ->
w2n child+280<=w2n previous ->placed_frame_buffer s parent ->
selected_output_range v scratchStart(w2n previous).
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero & _ & Win).
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)
by(left;unfold gas_cell;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=rollback_child_call \/f=incorporate_success_call) ->evaluate(f,u)=(None,z) ->
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\parent_memory_preserved u z parent).
{ intros f z Case Run.
assert(Post:indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
(forall i,buffer_offset i ->gas_cell z parent i=gas_cell u parent i)).
{ destruct Case as[->| ->].
- destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Run W)as(_ & _ & Iz & Vz & High & _).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold gas_cell;rewrite Mem;apply High;destruct Off as[->|[->| ->]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(beacon_success_merge head u z child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Above Name Active Pl Bo Gu Sites Run)as(_ & Iz & Fields).
split;[exact Iz|split].
+ left;rewrite Fields by(unfold success_parent_fields;cbn;tauto);unfold gas_cell;rewrite Mem;exact Zero.
+ intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold success_parent_fields;cbn;tauto. }
destruct Post as(Iz & Vz & B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(buffer_fields_transfer u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M) ltac:(destruct Case as[->| ->];cbn;tauto) Run _ (or_introl eq_refl)). }
destruct(message_arm_parent_memory u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm (or_introl eq_refl))as(Fields & Transfer).
assert(Pair:indexed_stack_state v parent previous bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(valid_message_arm p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name (reached_root _ _) Active Valid _ Arm (or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto) Run)as(A & B & _);auto. }
destruct Pair as(((Ev & Cur & Emp & StackP) & Handles) & Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(frame_slot_sound key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(arm_exit_copy_range v parent previous (load_table(memory s)rec 80) (load_table(memory s)rec 72)
(mapped_preserved _ _ _ _ Arm M) Fr Ev _ _ _ _).
- unfold buffer_below_rec,load_table;unfold gas_cell in Fields.
rewrite !Fields by(unfold buffer_offset;auto);rewrite Mem.
destruct Original as(fp & Fp & Lo & Room & End).
destruct Joint as(_ & (e & rr & aa & ak & _ & _ & _ & (Ac & _ & _ & Stack0) & _) & _).
unfold active_child in Ac,Ch;rewrite Ch in Ac;injection Ac as <-.
destruct Stack0 as(base & sp & cap & cursor & top & _ & _ & _ & _ & _ & _ & _ & _ & Fc & _ & Ct & Bound).
rewrite Fp in Fc;injection Fc as <-.
exact(conj Lo(conj Room(N.le_trans _ _ (w2n previous) End ltac:(lia)))).
- unfold has_word;rewrite Words by auto;exact Hsize.
- unfold has_word;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold load_table;unfold gas_cell in Fields;rewrite Fields by(unfold buffer_offset;auto);rewrite Mem;exact Fit.
Qed.
End Qz2511.

Module Qz2512.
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
Import Qz1a70 Qz1f6a Qz2319 Qz12c Qzb Qz2d7 Qz96 Qz136 Qz1b20 Qz120e Qz1212 Qz1210 Qz1e Qz1b0f Qz1ba7 Qzf Qz819 Qz1aee Qz1aef.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem success_reservations {F}(u t:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,t) ->
preserves_reservations u t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell u msg i).
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & _ & MF & FH & _).
destruct(success_heap_growth u t hp M Ptr Al Limit Run)as(top & P & A & Span).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(protected_success_word u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a (or_introl(or_introl(or_introl(or_introl Cell))))). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(layout_reservations u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
(proj1 L) P A Span _ _ D B Keep);refine(success_layout_key u t None _ _ (proj1 M) Run);cbn;auto.
- intros i Off;unfold gas_cell;apply Keep;right;right;left.
pose proof(w2n_lt hp);unfold contained_word;rewrite frame_slot_offset by(cbn in Off;lia);cbn in Off;lia.
Qed.
End Qz2512.

Module Qz2513.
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
Import Qz1c4 Qz2478 Qz2512 Qz1f6a Qz2320 Qz1b0d Qz12c Qzd Qz1b15 Qz1b10 Qzb Qz1acd Qz1add Qz1b11 Qz2d7 Qz96 Qz136 Qz1b20 Qzd9f Qz3c6 Qz120e Qz1212 Qz1e Qz1b16 Qz1afd Qz1af3 Qz1b17 Qz1b1a Qzeb Qz1b0f Qz1d0 Qz769 Qz1c46 Qz1ba7 Qzf Qz499 Qz2057 Qz6f Qz1aee Qz496 Qz1a0 Qz209 Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem saved_scratch_merge {F}(s t:state 64 F) parent child hp (P:footprint):
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->has_word s(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->outside_refund parent a /\a<>(parent+n2w 96)%w) ->
owned_merge_log s parent P ->repayment_union_sites s P ->
evaluate(incorporate_success_call,s)=(None,t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(success_call_entered incorporate_success_call s s t child None (proj1 M) Ch (reached_root _ _) Run (or_introl eq_refl))as Visit.
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(en:=success_entry s child)in *;change(evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
exact(success_body_owned_log_frame_scratch s en z parent child hp rv P M Visit Fr Gap Ev Ev eq_refl Hp Hi Band Pub Away Own Union Call).
Qed.

Theorem success_previous_words {F}(u t:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,t) ->
forall i,i<=80 ->gas_cell t previous i=gas_cell u previous i.
Proof.
intros C In Pk Low Gap Mu Fr Above Ch I Logs Floor Run i Small.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & _ & Limit & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(P:=fun a=>a=(parent+n2w 88)%w \/a=(previous+n2w i)%w).
assert(Where:forall a,P a ->w2n a=w2n parent+88 \/w2n a=w2n previous+i).
{ intros a [->| ->];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);tauto. }
assert(High:forall a,P a ->scratchStart<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a A;specialize(Where a A);split;[intros j J Eq|intro Eq];subst a.
- destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Pk as(tab & kk & nn & oo & cc & sz & st & Htab & Ready & Order0 & OwnLog & Bound & Later & Clear).
pose proof Order0 as(_ & O0 & N0 & K0 & Tb).
assert(Log:owned_merge_log u parent P).
{ destruct OwnLog as(l & data & count & cap & Slot & Vec & Ll & Top & Pos & Fit & Span & Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
specialize(Later l Slot).
destruct(Clear l data cap Slot (proj1 Vec) (proj2(proj2 Vec)) ltac:(pose proof(w2n_lt l);lia))as(Higher & Lower).
intros a A [(j & J & ->)|Cell];specialize(Where _ A).
- cbn in J;rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- destruct(N.lt_ge_cases (w2n data) scratchStart)as[Heap|Scratch];[|specialize(Higher Scratch);lia].
destruct(Lower Heap (cap-1) ltac:(lia))as((h & _ & Edge & Max) & _).
change(w2n h<=scratchStart)in Max;pose proof(High a A);lia. }
assert(Union:repayment_union_sites u P).
{ pose proof(pair_owned u parent previous(full_pair u parent previous Pk))as Own0.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
assert(D0:Qz1b15.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(owned_sites_from_loop u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(owned_packet_parts u u parent Own0 eq_refl eq_refl (fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(refund_obligation2 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo a A.
exact(pop_reserved_clear u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(deletion_destination u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(union_entry_floor u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab kk nn oo cc sz st).
{ refine(bounded_deletion_frame u en tab kk nn oo cc sz st Ready(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros a A;specialize(Where _ A).
split;[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;lia]. }
exact(saved_scratch_merge u t parent child hp P Mu Fr Above (proj1(proj1 I)) Ch Ptr Limit
(fun a A=>or_intror(High a A)) (or_introl eq_refl) Away Log Union Run _ (or_intror eq_refl)).
Qed.

Theorem success_saved_exit (u t:state 64 HostMemory.HostMemory) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,t) ->
saved_exit u t parent previous bs tx msg fence first.
Proof.
intros C In Pk Low Gap M Fr Above Ch I Logs Floor Run.
destruct(success_reservations u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor Run)as(Pres & Slots).
pose proof(success_previous_words u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk Low Gap M Fr Above Ch I Logs Floor Run)as Words.
pose proof(proj1 I)as(Ev & Cur & _).
refine(conj _(conj _(conj _(conj Pres(conj Slots _))))).
- unfold active_child;rewrite(success_layout_key u t None (strlit "ev") ltac:(cbn;auto) (proj1 M) Run);exact Ev.
- rewrite(success_layout_key u t None (strlit "cur_cont") ltac:(cbn;auto) (proj1 M) Run);exact Cur.
- intros a ([(i & Small & ->)|Hi] & _);[apply Words;lia|].
exact(success_target_words u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor Run a(or_intror Hi)).
- intros i J;apply Words;lia.
Qed.
End Qz2513.

Module Qz2514.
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
Import Qz1a6c Qz2478 Qz2487 Qz250e Qz250d Qz2513 Qz1f69 Qz1f6a Qzd77 Qz12c Qz4a2 Qzb Qz1223 Qz2d9 Qz2d7 Qz136 Qz1b20 Qz120e Qz1e Qz4a4 Qz1b0f Qz1ba7 Qzf Qz1af0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem returned_arm_saved (head u v:state 64 HostMemory.HostMemory) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->gas_cell u parent 216=Word(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(returned_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
saved_exit u v parent previous bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
unfold returned_message_arm in Arm.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
exact(saved_exit_trans u c v parent previous bs tx msg fence first
(success_saved_exit u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)
(result_saved bs pl rows n bo arr tx log builder msg fence first c v cleanup_result parent previous o
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Low Gap Bc Ic ZeroC Tail Ok)).
Qed.
End Qz2514.

Module Qz2515.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qz1a70 Qz2321 Qz2478 Qz2487 Qz250d Qzd77 Qz12c Qz4a2 Qz973 Qz1222 Qz1223 Qz2d9 Qz96 Qz136 Qz120a Qz120e Qz11 Qz487 Qz1212 Qz1210 Qz1e Qz1226 Qz976 Qz4a4 Qzee9 Qz49c Qz1227 Qz13fd Qz1c6a Qz1a68 Qzf Qz13fe Qz1a0 Qz122c Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2344 Qz2486 Qz2232 Qz2322 Qz21ff Qz250e Qzf0e Qzd9f Qza0 Qz2343 Qze14 Qzef0.
Theorem creation_result (s t:S) ev rec r bs tx msg fence first:
mapped s ->frame_record ev ->startup_stack s ev rec ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
record_room tx msg s ->evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
finish_kept s bs tx msg fence first ev rec t /\record_room tx msg t.
Proof.
intros M Fr (Act & Cur & (empty & Emp) & Stack) Low Gap Bank Room Run Flow.
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i [8;16;232] ->gas_cell x ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(return_bank_frame s x ev rec Slots Bank)as Bk.
assert(Sx:startup_stack x ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite frame_slot_offset in A by lia;lia. }
assert(Prev:forall i,i<=80 ->gas_cell z rec i=gas_cell s rec i).
{ intros i Small;rewrite(discard_push_previous x z [Var Local(strlit "av")] ev rec r Mx Fr Sx Gap Bk Push Flow i Small).
apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(High:forall a,destruct_watch ev a ->memory z a=memory s a).
{ intros a A;rewrite(discard_push_target x z [Var Local(strlit "av")] ev rec r Mx Fr Sx Push Flow a A).
apply Clear;intros i I;apply(proj2(watch_position ev a Fr A));cbn in I;lia. }
destruct(low_return_records tx msg s z Room (eq_trans D Dx)(eq_trans B Bx)
ltac:(rewrite G in Keys;apply Keys;cbn;tauto) W)as(Calls & RoomZ).
apply(good_frame s bs tx msg fence first ev rec z t End).
refine(conj(conj _(conj Calls High)) RoomZ).
refine(conj Ez(conj Cz(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|Hi] & _);[apply Prev;lia|exact(High _ (or_intror Hi))].
- intros owns Rt;refine(runtime_tables_heap_frame s z _ _ _ _ _ _ Rt (eq_trans D Dx)(eq_trans B Bx) _ W).
intros k H;rewrite G in Keys;apply Keys;unfold catalog_leaf_keys;apply List.in_or_app;now right.
- intros i J;unfold gas_cell;apply W.
destruct Room as(h & _ & Max & EndM & _);pose proof(w2n_lt h);cbn in J;rewrite frame_slot_offset by lia;lia.
- intros i I;apply Prev;lia.
Qed.
End Qz2515.

Module Qz2516.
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
Import Qz1a6c Qz2478 Qz2487 Qz250e Qz250d Qz2513 Qz1f69 Qz1f6a Qzd77 Qz12c Qz4a2 Qzb Qz1223 Qz2d9 Qz2d7 Qz136 Qz1b20 Qz120e Qz1e Qz4a4 Qz1b0f Qz1ba7 Qzf Qz1af0.
Import Qz2515 Qz2486 Qz2322 Qz21ff Qz2323 Qz2320 Qz2343 Qz4a5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem normal_arm_kept (head u v:state 64 HostMemory.HostMemory) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
finish_kept u bs tx msg fence first parent previous v /\record_room tx msg v.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
destruct(creation_result c v parent previous o bs tx msg fence first (mapped_preserved _ _ _ _ Succ Mu)
Fr (proj1 Ic) Low Gap Bc (tables_room bs pl rows n bo arr tx log builder msg fence first c (proj1(proj1(proj2 Ic)))) Tail Ok)
as((Exit & Calls & High) & Room).
pose proof(success_records u c child parent previous bs pl rows n bo arr tx log buf msg fence first
Mu Fr Above Ch Iu Sites Succ)as Records.
refine(conj (conj (saved_exit_trans u c v parent previous bs tx msg fence first
(success_saved_exit u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ) Exit)
(conj (call_records_trans u c v tx msg Records Calls) _)) Room).
intros a W;rewrite(High a W).
exact(success_target_words u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu Succ a W).
Qed.
End Qz2516.

Module Qz2517.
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
Import Qz1a70 Qz1f6b Qz12c Qz136 Qz1b20 Qz1b17 Qz1b1a Qz432 Qz1ba7 Qz1b21 Qzf Qz819.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Lemma creation_packet {F}(x s:state 64 F)bs tx msg fence first p r:
frame_record p ->memaddrs s=memaddrs x ->
(forall low,allocated_through low(globals x) ->allocated_through low(globals s)) ->
preserves_reservations x s bs tx msg fence first ->
reserved_chain x bs tx msg fence first [(p,r)] ->full_packet x p r ->
reserved_log x bs tx msg fence first p ->
(forall a,w2n r+104<=w2n a ->memory s a=memory x a) ->
(forall b len,relocated_segment x p b len ->forall a,contained_word b len a ->owned_packet_cell x p a ->
memory s a=memory x a) ->
reserved_chain s bs tx msg fence first [(p,r)] /\full_packet s p r /\reserved_log s bs tx msg fence first p.
Proof.
intros Fr D Mono Pres (owns & R & Seg) Full Log High Low.
assert(K:forall a,owned_packet_cell x p a ->memory s a=memory x a).
{ intros a A;pose proof R as(hp & os & fs & ws & H & _).
pose proof(full_pair x p r Full)as Pair.
destruct(pair_cells_above x p r hp Pair H Fr a A)as[Bound|Above];[|exact(High a Above)].
destruct(packet_heap_reserved x p r hp a Pair Fr H A Bound)as(b & len & Rg & Cont).
exact(Low b len Rg a Cont A). }
split.
- exists owns;split;[exact(Pres owns R)|].
intros q u [Eq|[]] b len T;injection Eq as <- <-.
exact(Seg p r (or_introl eq_refl)b len(relocated_back x s p r b len Full K T)).
- split;[exact(full_packet_frame x s p r Full D Mono K)|].
intros l data cap Slot Data Cap Small Heap.
destruct Full as(tab & keys & nodes & ord & max & size & stride & Tab & _).
assert(P:gas_cell x p 88=panSem.Word l).
{ rewrite <-Slot;unfold gas_cell;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell s l i=gas_cell x l i).
{ intros i I;unfold gas_cell;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B & X & T & O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
Qed.
End Qz2517.

Module Qz2518.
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




Import Qz2478 Qz2485 Qz12c Qz12a Qz257 Qzb Qz4a5 Qz37d Qz18f Qz2d9 Qz136 Qzd9f Qz49a Qz1e Qz49c Qza0 Qzf Qz171.
Import Qz2232 Qz21ff Qz2322 Qz2325.
Import Qz2486.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (base:S)(bs tx msg fence first parent prev:word 64).
Context (Low:scratchStart<=w2n prev)(Gap:w2n prev+104<=w2n parent)(Limit:w2n msg+176<=scratchStart).
Let Good:=fun s=>finish_kept base bs tx msg fence first parent prev s /\record_room tx msg s.

Lemma normal_creation_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
(forall x u,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->Good u) ->
evaluate(dispatch_before_release,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s create_dispatch_guard=Some(ValWord(n2w 1))) by(unfold create_dispatch_guard;cbn [eval];rewrite Kind;reflexivity).
let other:=eval cbv delta [dispatch_before_release finish_dispatch] iota beta zeta in (match dispatch_before_release with If _ _ b=>b|_=>panLang.Skip end) in change(evaluate(If create_dispatch_guard create_dispatch other,s)=(o,t)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(evaluate(create_dispatch,s)=(o,t)) in Body;rewrite(proj1 create_choice_shape) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
change(eval s(Var Global(strlit "evm_empty"))) with (FLOOKUP(globals s)(strlit "evm_empty")) in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals (locals s |+ (strlit "empty", ValWord empty)) s) with x in Body.
destruct(evaluate(create_choice,x)) as[r v] eqn:Choice;injection Body as <- <-.
assert(Cx:has_word x(strlit "child")child) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn [evaluate_body] in Choice;fold test in Choice.
assert(Read:exists err,eval x(child_gas_load 160)=Some(ValWord err)).
{ unfold test in Choice;cbn [eval] in Choice;destruct(eval x(child_gas_load 160)) as[[[w]| | ]|] eqn:R;try(eexists;reflexivity);injection Choice as <- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err & E).
pose proof(read_cell_word _ _ _ _ (Qzb.increment_eval x _ _ (n2w 160) Cx) E) as Cell.
change(gas_cell s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as <-.
assert(T:eval x test=Some(ValWord(n2w 0))) by(unfold test;cbn [eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(successful_create_result,x)=(r,v)) in Choice.
assert(Ex:has_word x(strlit "empty")empty)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with (s:=v);[reflexivity|exact(Arm x v eq_refl Cx Ex Choice)].
Qed.

Theorem saved_normal_creation (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall x u o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_creation_choice s u child empty o K Ch Empty Flag
(fun x z E C Emp R=>Arms x z o E C Emp R F) B F). }
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
destruct(Keep u None Prefix(or_introl eq_refl))as((X & C & W) & Room).
destruct(records_release base tx msg parent u t _ Mu Fr Ev Run (conj C(conj Room W)))as(Ct & Rt & Wt).
exact(conj(conj(saved_release base bs tx msg fence first parent prev Low Gap Limit u t _ Mu Fr Ev Run X)
(conj Ct Wt))Rt).
Qed.



End Dispatch.
End Qz2518.

Module Qz2519.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1990 Qz1a7f Qz1a80 Qz1a82 Qzd77 Qz12c Qzd Qzb Qz96 Qzd6c Qz1e Qz2ef Qz1d0 Qzf0f Qzdf4 Qze66 Qz1607 Qz11b7 Qzf Qz819 Qz123c Qza12 Qzf8b Qz15 Qz1a0 Qze6a Qze32.
Import Qza0 Qz2466 Qzd7b Qz1a6d Qzf20 Qz169b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem owner_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first (packet:word 64) address off tab key value ret:
let builder:=BuilderKeyBuffer buf in
mapped start ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In off [16;48;64] ->gas_cell s tx off=Word tab ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz15.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
epilogue_protected s t /\replay_extension s t bs tx msg /\setter_words s t bs tx msg fence first.
Proof.
intros builder Ms (prior & (rn & L & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & Cv) & _)
Before After Field Slot T K V At Run.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz15.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
destruct(O hp rn H N off Field)as(q & Sq & Tr & Far & _).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:truncate_row en next r).
{ apply(truncate_row_raise_bound en hp next r);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp r Tr De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp r b len Tr Seg).
pose proof(Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
rewrite <-Addr in Te.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byt & _).
destruct(setter_layout_globals en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys & top & P & _ & Grow).
split.
{ refine(epilogue_trans s fin t _ (epilogue_frame fin t Ft)).
split.
- intros a Hi;rewrite(reusable_set_high en fin next r key value rv(proj1 Rs) Hen (proj2 Span)Me Te Ke Ve Ev a Hi).
apply Jf;[right;lia|lia].
- split.
+ intros k I;rewrite Keys by(cbn[setter_layout_keys map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+ split;[exact(eq_trans Dom De)|].
intros low(h & Ph & Rg);unfold heap_ptr_at in H;rewrite H in Ph;injection Ph as <-.
exists top;split;[exact P|lia]. }
split;[|].
2: { intros owns (h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds)
b len Own Low a Cell.
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
destruct(journal_mutable_spec off ltac:(cbn in Field;cbn;tauto))as(spec & Tin & Mut & Eq);subst off.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd & Clear).
assert(item=r)by(apply(reusable_address_unique s hp hp item r Rd Ready);congruence).
subst item;destruct(Bounds b len Own)as(Lo & Sz & Roof).
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(separated_row_set_word en fin next r key value rv a (proj1 Rs) Hen (proj2 Span) Me Te Ke Ve Ev).
exists b,len;exact(conj Lo(conj Sz(conj(N.le_trans _ _ _ Roof(proj1 Span))(conj(proj1(apart_as_segments _ r)Clear b len Own)Cell)))).
- apply Jf;unfold contained_word in Cell;[left;lia|lia]. }
refine(replay_trans s fin t bs tx msg _ (replay_frame fin t bs tx msg Ft)).
intros Reads.
assert(Keep:forall a,undo_read_cell s bs tx msg old fresh warm a ->memory fin a=memory s a).
{ intros a A.
destruct(replay_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & R & Low & Sz & End & C).
transitivity(memory en a).
- apply(separated_row_set_word en fin next r key value rv a (proj1 Rs) Hen (proj2 Span) Me Te Ke Ve Ev).
exists b,len;exact(conj Low(conj Sz(conj (N.le_trans _ _ _ End(proj1 Span))(conj(proj1(apart_as_segments _ r)Apart b len R)C)))).
- apply Jf;[left;unfold contained_word in C;lia|].
destruct A as[B|[X|[Y|(u & c & k & J & Peer & Seg & Cont)]]];try(unfold contained_word in *;lia).
pose proof(proj2(proj1 Gr u J)log journal_bytes c k ltac:(left;left;right;right;right;left;right;auto) Seg).
unfold contained_word,segment_apart in *;lia. }
split.
- exact(beacon_reads_keep s fin bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P
(N.le_trans _ _ _ (proj1 Span)(proj1 Grow)) (eq_trans Dom De)(eq_trans Byt Be) Reads Keep).
- intros i J;unfold gas_cell;apply Keep;right;right;left;unfold contained_word;pose proof(w2n_lt hp);destruct J as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2519.

Module Qz251a.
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
Import Qz1a7f Qz1a82 Qz2465 Qzf1f Qz12c Qz96 Qz136 Qzd9f Qzfc5 Qzf0e Qz769 Qzf Qz11ad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Definition setter_child {F}(s:state 64 F) child rec bs tx msg:Prop:=
startup_stack s child rec /\placed_frame_buffer s child /\child_message_links s child msg /\
beacon_reads s bs tx msg.

Lemma setter_child_frame {F}(s t:state 64 F) child rec bs tx msg:
frame_record child ->setter_protected s t ->replay_extension s t bs tx msg ->
setter_child s child rec bs tx msg ->setter_child t child rec bs tx msg.
Proof.
intros Fr Prot R ((A & Cur & (ew & Empty) & base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top) & Buf & Links & Reads).
destruct(Prot top High)as(W & K & _).
destruct(R Reads)as(Rt & Cells).
assert(H:forall i,i<=232 ->gas_cell t child i=gas_cell s child i).
{ intros i L;unfold gas_cell;apply W;destruct Fr as(Lo & Hi & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);
rewrite frame_slot_offset by lia;lia. }
split.
- split;[unfold active_child;rewrite K by(cbn;tauto);exact A|].
split;[rewrite K by(cbn;tauto);exact Cur|].
split;[exists ew;rewrite K by(cbn;tauto);exact Empty|].
exists base,sp,cap,fp,top;rewrite !H by lia.
rewrite(K(strlit "scratch_ptr")), (K(strlit "frame_mem_ptr"))by(cbn;tauto).
exact(conj B(conj Sp(conj Cap(conj Size(conj Limit(conj Low(conj Gap(conj High(conj Bottom(conj Floor(conj Ordered Top))))))))))).
- split;[apply(buffer_fields_transfer s t child);[apply K;cbn;tauto|intros i I;apply H;unfold buffer_offset in I;lia|exact Buf]|].
split;[|exact Rt];unfold child_message_links,load_table;unfold gas_cell in H,Cells.
rewrite !H by lia;rewrite !Cells by auto;exact Links.
Qed.
End Qz251a.

Module Qz251b.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.
Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.
Import Base Classical.
Import panSem.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import extra.
Import panLang.
Import lemmas.
Import Qzf Qzd Qz1a0 Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qze32 Qza12 Qz819 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz96 Qz17d9.
Import Qz1607 Qze6d Qze6a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import words.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636.
Import Qz1707 Qza0.
Import Qzd79 Qzd78.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qza12 Qz1a0 Qz1210 Qz162b Qz1629 Qz170b Qz281 Qzd6c.

Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Qzdff Qzd7b Qz1bd Qzd7d Qzd80 Qz12c Qz96.
Import Qz1ae9 Qze6a Qze32 Qz1607 Qzf1f Qz769 Qz136.
Import ffi.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qz150d Qzd71 Qzd5b Qz45e.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa.
Import Qz13fc Qz14fe Qzd6c Qzdee Qz1566.
Import Qz1565.
Import Qz156a Qz176d.
Import Qzd8d.
Import Qzd7d.



Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19f9 Qza0f Qz19a Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e.
Import Qz849.

Import Qz19cd.
Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1e01 Qz1deb Qz1dac Qz30f Qz1029 Qz1de3 Qz989 Qz483 Qz258 Qz5c2 Qz5c0 Qz1c Qz256 Qz1a79 ProtectedGlobal Qz348 Qz1e2 Qz7f2 Qz9a2 Qz19f.
Import Qz1e77 Qz1a25.
Import Qzf0f Qz1a23.


Import Qzf Qz99 Qz9d Qz1c6 Qzb4 Qz129.
Import Qz970 Qza2d Qzb0 Qz13b Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz822 Qza0.
Import Qz7da Qz81f Qz1bd Qz19d.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz1439 Qz1e3.
Import Qz143d Qz1436 Qz1431.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445.
Import Qz1447 Qz14d3.

Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz14e7.
Import Qz14fa Qz14fb Qz1b8 Qza1.
Import Qz14fc Qz14d4 Qz14eb Qz1446.
Import Qz197f Qz19cf Qz18cb Qz18e3.
Import Qz14fd Qz1e5d Qz145a.
Import Qz1ef7 Qz1e78 Qz14ff.
Import Qze0e Qza01 Qzd5 Qza07.
Import Qzd80 Qz84d Qz84b Qzc45 Qzd81 Qz848 Qzd7b Qz89e.
Import Qz1ef9 Qz192c Qz1210 Qz1ef6 Qzf20.
Import Qz186a Qz1dab Qz847 Qza12 Qzc42 Qzd75 Qza0c Qz819 Qz5bd Qz1a0 Qz9b Qz96.
Import Qz1cae Qz1cad Qzd Qzb Qz1d0 Qzd7a Qz1e Qz15 Qz1dd Qz2ef Qz80b.
Import Qz176f Qz1efa Qz1de9 Qzdff.
Open Scope N_scope.

(* Runtime tables after a step that keeps the band [bs,hp) and grows the heap by at least 24 bytes, owning in addition the
   24-byte block at the old heap pointer. *)
Theorem runtime_tables_with_key {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp+24<=w2n stop ->w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first(with_authority owns hp).
Proof.
intros RT Pre Ptr Stop Al Lo Hi BG TG Dom Byte Band.
pose proof RT as(h & old & fresh & warm & H & Ah & Hh & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(warm_heap_unique _ h hp H Ptr)as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(lookup_cells_above_block s bs tx msg fence first hp owns old fresh warm RT Pre Ptr Gr a C)as(La & Ha);exact(Band a La Ha). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len[O|[-> ->]];[specialize(Bounds b len O);lia|split;[lia|split;[lia|lia]]]]].
pose proof(runtime_group_data_frame s t hp stop _ _ Gr ltac:(lia) Dom Byte
(fun r b len a I Seg Word=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg Word))))))))))as G2.
split;[|exact(proj2 G2)].
intros r I;destruct(proj1 G2 r I)as(R & A);split;[exact R|].
intros b n c k[O|[-> ->]]Seg;[exact(A b n c k O Seg)|].
destruct(proj1 Gr r I)as((Src & _ & Str & Cont) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Cont Src Str c k Seg)as(_ & _ & Ck).
right;exact Ck.
Qed.
End Qz251b.

Module Qz251c.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.
Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.
Import Base Classical.
Import panSem.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import extra.
Import panLang.
Import lemmas.
Import Qzf Qzd Qz1a0 Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qze32 Qza12 Qz819 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz96 Qz17d9.
Import Qz1607 Qze6d Qze6a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import words.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636.
Import Qz1707 Qza0.
Import Qzd79 Qzd78.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qza12 Qz1a0 Qz1210 Qz162b Qz1629 Qz170b Qz281 Qzd6c.

Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Qzdff Qzd7b Qz1bd Qzd7d Qzd80 Qz12c Qz96.
Import Qz1ae9 Qze6a Qze32 Qz1607 Qzf1f Qz769 Qz136.
Import ffi.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qz150d Qzd71 Qzd5b Qz45e.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa.
Import Qz13fc Qz14fe Qzd6c Qzdee Qz1566.
Import Qz1565.
Import Qz156a Qz176d.
Import Qzd8d.
Import Qzd7d.



Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19f9 Qza0f Qz19a Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e.
Import Qz849.

Import Qz19cd.
Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1e01 Qz1deb Qz1dac Qz30f Qz1029 Qz1de3 Qz989 Qz483 Qz258 Qz5c2 Qz5c0 Qz1c Qz256 Qz1a79 ProtectedGlobal Qz348 Qz1e2 Qz7f2 Qz9a2 Qz19f.
Import Qz1e77 Qz1a25.
Import Qzf0f Qz1a23.


Import Qzf Qz99 Qz9d Qz1c6 Qzb4 Qz129.
Import Qz970 Qza2d Qzb0 Qz13b Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz822 Qza0.
Import Qz7da Qz81f Qz1bd Qz19d.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz1439 Qz1e3.
Import Qz143d Qz1436 Qz1431.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445.
Import Qz1447 Qz14d3.

Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz14e7.
Import Qz14fa Qz14fb Qz1b8 Qza1.
Import Qz14fc Qz14d4 Qz14eb Qz1446.
Import Qz197f Qz19cf Qz18cb Qz18e3.
Import Qz14fd Qz1e5d Qz145a.
Import Qz1ef7 Qz1e78 Qz14ff.
Import Qze0e Qza01 Qzd5 Qza07.
Import Qzd80 Qz84d Qz84b Qzc45 Qzd81 Qz848 Qzd7b Qz89e.
Import Qz1ef9 Qz192c Qz1210 Qz1ef6 Qzf20.
Import Qz186a Qz1dab Qz847 Qza12 Qzc42 Qzd75 Qza0c Qz819 Qz5bd Qz1a0 Qz9b Qz96.
Import Qz1cae Qz1cad Qzd Qzb Qz1d0 Qzd7a Qz1e Qz15 Qz1dd Qz2ef Qz80b.
Import Qz176f Qz1efa Qz1de9 Qzdff.
Import Qz251b.
Open Scope N_scope.

(* runtime_tables_with_key for a block of any size sz>=24 at the old heap pointer. *)
Theorem runtime_tables_with_block {F}(s t:state 64 F)bs tx msg fence first hp stop owns(sz:N):
24<=sz ->
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp+sz<=w2n stop ->w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first(fun b n0=>owns b n0 \/(b=hp /\n0=sz)).
Proof.
intros L24 RT Pre Ptr Stop Al Lo Hi BG TG Dom Byte Band.
pose proof RT as(h & old & fresh & warm & H & Ah & Hh & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(warm_heap_unique _ h hp H Ptr)as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(lookup_cells_above_block s bs tx msg fence first hp owns old fresh warm RT Pre Ptr Gr a C)as(La & Ha);exact(Band a La Ha). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len[O|[-> ->]];[specialize(Bounds b len O);lia|split;[lia|split;[lia|lia]]]]].
pose proof(runtime_group_data_frame s t hp stop _ _ Gr ltac:(lia) Dom Byte
(fun r b len a I Seg Word=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg Word))))))))))as G2.
split;[|exact(proj2 G2)].
intros r I;destruct(proj1 G2 r I)as(R & A);split;[exact R|].
intros b n c k[O|[-> ->]]Seg;[exact(A b n c k O Seg)|].
destruct(proj1 Gr r I)as((Src & _ & Str & Cont) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Cont Src Str c k Seg)as(_ & _ & Ck).
right;exact Ck.
Qed.
End Qz251c.

Module Qz251d.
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
Import Qzd80 Qz21ff Qz1a7f Qz1a82 Qz12c Qz1c13 Qz170b Qz96 Qz1ce7 Qz1210 Qz18d2 Qz192c Qz251c Qzd81 Qzf20 Qzf Qz819 Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition hash_reservations {F}(s t:state 64 F)bs tx msg fence first hp:Prop:=
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first(fun b len=>owns b len \/(b=hp /\len=32)).

Lemma hash_resources {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top:
let Tables:=fun u:state 64 F=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
Tables s ->Tables t ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp+32<=w2n top<=w2n heap_limit ->
globals t=globals s |+ (strlit "heap_ptr",ValWord top) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
hash_reservations s t bs tx msg fence first hp /\call_records s t tx msg /\replay_extension s t bs tx msg.
Proof.
intros Tables Ts Tt H P A Span Gl D B W.
split.
{ intros owns R.
pose proof(combine_runtime_regions s bs tx msg fence first owns
(message_table_regions bs pl rows n bo arr tx log builder fence first) R Ts)as Both.
pose proof(runtime_tables_with_block s t bs tx msg fence first hp top _ 32 ltac:(lia) Both
(or_intror(message_prefix_region bs pl rows n bo arr tx log builder fence first)) H P A
(proj1 Span)(proj2 Span) ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity) D B W)as Extended.
refine(runtime_table_restriction _ _ _ _ _ _ _ _ _ Extended).
intros b len [I|I];[left;now left|now right]. }
split;[exact(call_records_heap s t bs pl rows n bo arr tx log builder msg fence first hp Ts Tt H D B W)|].
destruct Ts as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H (proj1 Lay))as E;subst h.
assert(K:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a I;apply W.
- exact(lookup_layout_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a I).
- exact(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a I). }
intros Reads;split.
- refine(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P ltac:(lia) D B Reads _).
intros a I;apply K;destruct I as[C|[C|[C|(r & b & len & R & _ & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
do 3 right;exists r,b,len;auto.
- intros i I;unfold gas_cell;apply K;right;right;left.
destruct Lay as(_ & _ & _ & _ & _ & _ & M & L & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz251d.

Module Qz251e.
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
Import Qz21ff Qz247f Qz247c Qz2203 Qz21e3 Qz1a7f Qz2480 Qz2483 Qz1a70 Qz1a82 Qz2044 Qz12c Qz170b Qz96 Qz136 Qz1b23 Qz1eda Qzdff Qzd81 Qzf Qz819 Qz1a0 Qzdfe Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Lemma fee_then_install {F}(en c x:state 64 F) child hp top:
frame_record child ->child_fee_frame en c child ->table_heap_frame c x hp top ->
table_heap_frame en x hp top.
Proof.
intros Fr(G & D & B & Fee)[H T Al Span Bs Ts Dom Byte Words].
assert(Low:forall a,w2n a+8<=scratchStart ->memory c a=memory en a).
{ apply(recovery_low en c child Fr);refine(conj G(conj D(conj B _))).
intros a A;apply Fee;intros i I;apply A;cbn in I|-*;tauto. }
constructor.
- unfold heap_ptr_at in H;now rewrite G in H.
- exact T.
- exact Al.
- exact Span.
- now rewrite Bs,G.
- now rewrite Ts,G.
- now rewrite Dom,D.
- now rewrite Byte,B.
- intros a A;rewrite(Words a A);apply Low;change(w2n heap_limit)with scratchStart in Span;lia.
Qed.

Lemma install_resources {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top:
table_heap_frame s t hp top ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first /\call_records s t tx msg /\replay_extension s t bs tx msg.
Proof.
intros Frame(h & old & fresh & warm & L).
destruct Frame as[Ptr P Al Span Bs Ts D B W].
pose proof L as(H & _ & Max & O1 & O2 & O3 & O4 & O5 & _ & _ & _ & _ & _ & Group & _).
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
split.
{ intros owns R;exact(reserved_tables_across_fresh_region s t bs tx msg fence first hp top owns owns
(fun _ _ I=>or_introl I) R Ptr P Al Span Bs Ts D B W). }
split.
{ refine(records_from_words s t tx msg hp top Ptr P(proj1 Span)D B _).
intros a I;apply W;exact(record_word_bound s tx msg hp Ptr ltac:(lia) ltac:(lia) a I). }
intros Reads;split.
- refine(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P (proj1 Span) D B Reads _).
intros a A;apply W;destruct A as[C|[C|[C|(r & b & len & I & _ & Seg & C)]]];unfold contained_word in C;try lia.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End);lia.
- intros i I;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma install_high {F}(en c x:state 64 F) child top:
child_fee_frame en c child ->globals x=globals c |+ (strlit "heap_ptr",ValWord top) ->
(forall a,scratchStart<=w2n a ->memory x a=memory c a) ->
recovery_safe en x child /\
(forall a,scratchStart<=w2n a ->outside_fee_words child a ->memory x a=memory en a).
Proof.
intros(G & _ & _ & Fee) Gl High.
assert(Keep:forall a,scratchStart<=w2n a ->outside_fee_words child a ->memory x a=memory en a).
{ intros a A I;rewrite(High a A);exact(Fee a I). }
split;[split|exact Keep].
- intros a A I;apply Keep;[exact A|intros i J;apply I;cbn in J|-*;tauto].
- intros k I;rewrite Gl,G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma install_key (en x:state 64 HostMemory.HostMemory) child msg bs tx message key:
frame_record child ->target_location en child msg bs ->gas_cell en child 112=panSem.Word message ->
call_records en x tx msg ->recovery_safe en x child ->gas_cell x message 32=panSem.Word key ->
separated_block_account_key bs key.
Proof.
intros Fr(pm & addr & Ptr & Field & Sep & Loc) Msg (Root & _) (High & _) Cell.
rewrite Msg in Ptr;injection Ptr as <-.
enough(E:gas_cell x message 32=gas_cell en message 32)by(rewrite E,Field in Cell;injection Cell as <-;exact Sep).
destruct Loc as[->|A];[exact Root|].
unfold gas_cell;apply High;[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror A))].
Qed.
End Qz251e.

Module Qz251f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4c0 Qz247c Qz12c Qzd Qzb Qz9c5 Qz203d Qz136 Qze0d Qzd9f Qz314 Qz1e Qz2ef Qz1a84 Qz1d0 Qz754 Qza1 Qzf Qzc7.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import extra.
Local Opaque evaluate guest_table.
Theorem normal_install_prefix {F}(s t:state 64 F) child message ret:
mapped s ->active_child s child ->has_word s(strlit "child")child ->has_word s(strlit "msg")message ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s creation_install_tail c /\has_word c(strlit "n")n /\w2n n<=65536 /\
gas_cell s child 128=panSem.Word n /\has_word c(strlit "msg")message /\active_child c child /\
child_fee_frame s c child /\evaluate(creation_install_tail,c)=(Some(panSem.Return ret),last) /\
memory_globals last=memory_globals t.
Proof.
intros M A Kid Msg Run.
destruct(returned_deposit_message s t child ret Kid Run)as(n & x & u & Length & Message & Size & Nx & Cx & Dx & Same & End & Site & Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:child_fee_frame s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0099.Qz247c.Move s child s x M Same Dx (Qze0d.reached_byte_order _ _ _ _ Site) Ps)as Px.
unfold create_deposit_tail in Tail;cbn [function_body guestFn_create_finish panLang.body] in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & p & ls & rt & val & z & last & Args & Look & _ & Words & At & Fees & ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(arithmetic_read_env (strlit "words_of")eq_refl _ _ _ _ Look (set_locals ls(dec_clock x)) z _ (proj1 Mx) Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D & _ & B & _).
assert(Pa:child_fee_frame s a child)by(exact(ProofBatch0099.Qz247c.Move s child x a Mx Read D B Px)).
assert(Aa:active_child a child)by(unfold active_child;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:has_word a(strlit "n")n)by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest a _ _ (frame_statement_exit q eq_refl) Fees)as(b & Reg & Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest b _ _ (frame_statement_exit q eq_refl) Fees')as(c & Bank & Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0099.Qz247c.fee_fields s child q eq_refl a None b Ma (conj Pa Aa) Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0099.Qz247c.fee_fields s child q eq_refl b None c (mapped_preserved _ _ _ _ Reg Ma) Pb Bank I)as Pc end.
assert(Visit:reached body s creation_install_tail c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:has_word c(strlit "n")n).
{ unfold has_word;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj (proj2 Pc)(conj(proj1 Pc)(conj Install End)))))))).
unfold has_word;rewrite McSlot;exact Msg.
Qed.
End Qz251f.

Module Qz2520.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c0 Qz12c Qzd Qz13b Qzb Qz1b8 Qz96 Qz136 Qz1e Qz1a84 Qz33b Qz1dd Qz1d0 Qz754 Qza0 Qz822 Qzf Qz1a0 Qzdfe Qzc7 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.

(* The operand is read after copying the code. A nested message can be
   in scratch, so retain the exact cell at the setter entry. *)
Definition installed_address {F}(s en:state 64 F):=exists msg key,
has_word s(strlit "msg")msg /\has_word en(strlit "addr")key /\
gas_cell en msg 32=Word key.

Theorem install_target {F}(s t:state 64 F)hp n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")n ->w2n n<=65536 ->
evaluate(creation_install_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached creation_install_tail s(function_body guestFn_set_code)en /\
has_word en(strlit "code")hp /\has_word en(strlit "code_len")n /\
w2n hp+w2n n<=w2n heap_limit /\
table_heap_frame s en hp (heap_next hp (n+n2w 8)%w) /\
globals en=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w)) /\
evaluate(function_body guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qza0.state_frame t=Qza0.state_frame fin /\installed_address s en /\
(forall addr,w2n heap_limit<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & AlAt & Al & At & Tail & ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (n+n2w 8)%w val (proj1 M) ltac:(unfold has_word;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity) Al)as(p & Ptr & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Range:w2n hp+w2n n<=w2n heap_limit).
{ specialize(Grow Fit);rewrite frame_slot_offset in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(seq_return_after q _ _ _ _ (frame_statement_exit q eq_refl) Tail)as(u & Copy & Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(seq_return_after q _ _ _ _ (frame_statement_exit q eq_refl) Next)as(v & SetCall & End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(returning_local_call c u None _ _ Copy)as(bd & lc & sc & rv & copied & (vs & A & L & _) & Eval & Frame & Names).
assert(CodeAt:code c=guest_table)by exact(path_code _ _ (proj1 M)_ _ At).
assert(Dst:has_word c(strlit "stored_code")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "n")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as <-|discriminate A].
assert(Fc:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(copied_range st copied hp (w2n n) rv eq_refl ltac:(rewrite n2w_w2n;reflexivity) ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _).
destruct(returning_local_call u v None _ _ SetCall)as(bd & env & sh & value & fin & Ent & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs & A & L & Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u (panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(scalar_load_word u _ _ Read)as(key & ->).
destruct(frame_operand_cell u (strlit "msg") 32 key Read)as(msg & Message & Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as <-.
assert(Fs:FLOOKUP guest_table(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(function_body guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal (@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(memcpy_globals st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/ scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n heap_limit)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp (heap_next hp (n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(return_zero_state _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj Gu (conj Body (conj Last (conj _ _))))))))).
- eapply(table_heap_frame_exit s u);[reflexivity|exact Heap].
- exists msg,key;split;[|split;[reflexivity|]].
+ unfold has_word in Message|-*;rewrite Names in Message;unfold c in Message;cbn [set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+ exact Cell.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
End Qz2520.

Module Qz2521.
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
Import Qz247c Qz251f Qz2482 Qz2520 Qz12c Qzd Qzb Qz33d Qze0d Qzd9f Qz1e Qz2ef Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz1a0 Qzdfe Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




(* Retain the reached setter rather than assuming a particular location
   for the nested message. *)
Theorem returned_setter {F}(s en mid:state 64 F) child message hp:
mapped en ->active_child en child ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
returned_deposit s en mid child message ->
exists c x y rv n key,
reached finish_body s (function_body guestFn_set_code)x /\
mapped c /\mapped x /\child_fee_frame en c child /\
gas_cell en child 128=panSem.Word n /\w2n n<=65536 /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")n /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\
w2n hp+w2n n<=w2n heap_limit /\
table_heap_frame c x hp (heap_next hp (n+n2w 8)%w) /\
globals x=globals c |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w)) /\
(forall a,scratchStart<=w2n a ->memory x a=memory c a) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
memory_globals mid=memory_globals y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros M A H Cap (_ & d & done & ret & At & Ch & Ms & Pre & Run & End).
assert(Md:mapped d)by(change(mapped(state_frame d));rewrite Pre;exact M).
assert(Ad:active_child d child)by(change(active_child(state_frame d)child);rewrite Pre;exact A).
destruct(normal_install_prefix d done child message ret Md Ad Ch Ms Run)
as(n & c & last & Visit & Narg & Small & Size & Msg & Active & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:child_fee_frame en c child)by(change(child_fee_frame(state_frame d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 C);exact H).
destruct(install_target c last hp n ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Heap & Globals & Body & Close & (m & key & LocalMsg & Addr & Cell) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
refine(conj(reached_trans _ _ _ _ _ _ At Enter)(conj Mc(conj(path_mapped _ _ _ _ Md Enter)
(conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(gas_cell(state_frame d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
rewrite(f_equal (@memory_globals _)End:memory_globals mid=memory_globals done),<-Back,
(f_equal (@memory_globals _)Close:memory_globals last=memory_globals y).
split;[reflexivity|split].
+ rewrite(f_equal (@memaddrs _ _)End:memaddrs mid=memaddrs done),D,
<-(f_equal (@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+ rewrite(f_equal (@be _ _)End:be mid=be done),B,
<-(f_equal (@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.
End Qz2521.

Module Qz2522.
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
Import Qz21ff Qz2482 Qz251e Qz1990 Qz1a6c Qz2148 Qz2480 Qz1a70 Qz1a82 Qz2521 Qzd77 Qz12c Qzd Qzb Qz33d Qz1937 Qz96 Qz136 Qzd9f Qzd6c Qz1e Qz1d0 Qza1 Qzf20 Qzf Qz1a0 Qzdfe Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Lemma setter_heap (en x:state 64 F) hp top:
mapped en ->G en ->Live en ->table_heap_frame en x hp top ->
globals x=globals en |+ (strlit "heap_ptr",ValWord top) ->
G x /\Live x.
Proof.
intros M Ge Le Heap Gl;split.
- destruct Heap as[H T Al Span Bs Ts D B W].
refine(beacon_read_heap head en x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top
M Ge PL Before ltac:(lia) Output Array Floor H T Al Span Bs Ts _ _ D B (fun a _=>W a)).
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(floored_live_heap en x hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)
Le Heap _ _ _ Before After);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.



End Install.
End Qz2522.

Module Qz2523.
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
Import Qz21ff Qz251d Qz251e Qz1990 Qz1a6c Qz1a70 Qz1a82 Qz2522 Qzd77 Qz170b Qzd6c Qz1e Qza0 Qz18d2 Qzf20 Qzf Qzdfe.
Import Qz2465.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.



Definition setter_effect (s t:state 64 F):Prop:=
G t /\Live t /\setter_protected s t /\preserves_reservations s t bs tx msg fence first /\
call_records s t tx msg /\replay_extension s t bs tx msg.

Lemma setter_effect_frame (s t:state 64 F):
state_frame t=state_frame s ->G s ->Live s ->setter_effect s t.
Proof.
intros E Gs Ls.
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t E Gs)
(conj(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s t E Ls)
(conj(setter_full s t(epilogue_frame s t E))(conj(preserve_reservations_frame s t _ _ _ _ _ E)
(conj(call_records_frame s t _ _ E)(replay_frame s t _ _ _ E)))))).
Qed.

Lemma setter_effect_trans (s x y:state 64 F):
setter_effect s x ->setter_effect x y ->setter_effect s y.
Proof.
intros(_ & _ & H & P & C & R)(Gy & Ly & H' & P' & C' & R').
exact(conj Gy(conj Ly(conj(setter_protected_trans s x y H H')
(conj(preserve_reservations_trans s x y _ _ _ _ _ P P')
(conj(call_records_trans s x y _ _ C C')(replay_trans s x y _ _ _ R R')))))).
Qed.

Lemma setter_effect_alloc (s t:state 64 F) hp top:
mapped s ->G s ->Live s ->table_heap_frame s t hp top ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->setter_effect s t.
Proof.
intros M Gs Ls Heap Keys High.
assert(Gl:globals t=globals s |+(strlit "heap_ptr",ValWord top)).
{ apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|N].
- subst k;exact(table_heap_after _ _ _ _ Heap).
- apply Keys;congruence. }
destruct(setter_heap head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t hp top M Gs Ls Heap Gl)as(Gt & Lt).
destruct(install_resources s t bs pl rows n bo arr tx log builder msg fence first hp top Heap
(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))))as(P & C & R).
refine(conj Gt(conj Lt(conj _(conj P(conj C R))))).
apply setter_full.
destruct Heap as[H T Al Span _ _ D _ _].
split;[exact High|split].
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- split;[exact D|intros low(p & Ptr & Bound)].
exists top;split;[exact T|rewrite(heap_fold s hp p H Ptr)in Bound;lia].
Qed.

Definition setter_progress (s t:state 64 F) hash:Prop:=
setter_effect s t /\hash_reservations s t bs tx msg fence first hash.

Lemma setter_advance (s x y:state 64 F) hash:
setter_progress s x hash ->setter_effect x y ->setter_progress s y hash.
Proof.
intros(E & Hash) Fxy;split;[exact(setter_effect_trans s x y E Fxy)|].
destruct Fxy as(_ & _ & _ & P & _);intros owns R;exact(P _ (Hash owns R)).
Qed.

Lemma setter_hash_progress (s t:state 64 F) hash:
G t ->Live t ->epilogue_protected s t ->hash_reservations s t bs tx msg fence first hash ->
call_records s t tx msg ->replay_extension s t bs tx msg ->setter_progress s t hash.
Proof.
intros Gt Lt H P C R;split;[|exact P].
refine(conj Gt(conj Lt(conj (setter_full s t H)(conj _(conj C R))))).
intros owns T;exact(runtime_table_restriction t bs tx msg fence first _ owns (fun b len I=>or_introl I)(P owns T)).
Qed.
End Effects.
End Qz2523.

Module Qz2524.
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
Import Qz1990 Qz1a6c Qz2523 Qzd77 Qz12c Qzd Qz1908 Qz1909 Qzb Qzd6c Qz1e Qz2ef Qz1d0 Qza0 Qza1 Qz1ed0 Qzf Qz1a0.
Import Qz2466.
Open Scope N_scope.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).
Local Lemma lookups:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.



Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.

Lemma commit_data (x y:state 64 F):
mapped x ->G x ->Live x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros M Gx Lx Data D B.
destruct(proj1(proj1 Gx))as(hp & _ & _ & _ & H & A & Cap & _).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
assert(Mem:memory y=memory x)by exact(f_equal fst Data).
refine(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y hp hp M Gx Lx _ _ _).
- constructor;[exact H|unfold heap_ptr_at;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem].
- intros;now rewrite Gl.
- intros;now rewrite Mem.
Qed.

Theorem commit_rule (s t:state 64 F) key ret:
mapped s ->G s ->Live s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\setter_words x y bs tx msg fence first) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\setter_words s y bs tx msg fence first).
assert(Lift:forall x,mapped x ->Step s x ->setter_words s x bs tx msg fence first ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|intros owns Rt b len O L a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx owns Rt b len O L a C)].
exact(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(commit_data x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\setter_words x y bs tx msg fence first ->P(state_frame y)).
{ intros (Sy & Wy).
pose proof(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(mapped_preserved _ _ _ _ Eval Mx)St (setter_words_trans s x y bs tx msg fence first (proj1(proj2(proj2(proj2 Sx)))) Wx Wy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros owns Rt b len O L a C;now rewrite(f_equal fst E:memory y=memory s)];exact(commit_data s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qz2524.

Module Qz2525.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz80b Qz1a72 Qz12c Qz96 Qzf0f Qz1659 Qzf20 Qz819 Qza12 Qz848 Qz1a0 Qze32.
Open Scope N_scope.
Import alignment.

Lemma hash_word_alignment (k hp:word 64):
w2n k+32<=w2n hp ->(forall a,query_words k 32 a ->contained_word k 32 a) ->aligned 3 k.
Proof.
intros End Q;apply aligned_iff;change(w2n k mod 8=0).
assert(Fit:w2n k+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(query_cell_address k 32 0 Fit ltac:(lia))as Eq.
assert(Lo:w2n k<=(w2n k+0)/8*8).
{ rewrite <-Eq;apply (proj1(Q _ ltac:(exists 0;split;[lia|reflexivity]))). }
lia.
Qed.
Lemma hash_undo_key {F}(s:state 64 F)bs tx msg fence first owns tab hp r (k:word 64):
runtime_tables_owning s bs tx msg fence first owns ->owns k 32 ->
(forall a,query_words k 32 a ->contained_word k 32 a) ->
gas_cell s tx 48=Word tab ->heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
undo_key s tab k.
Proof.
intros (h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _ & Bounds)
Buf Q Slot H E Tr.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(bound_row_nth _ _ _ 5%nat (Build_record_table 48 32 32 8) Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(gas_cell s tx 48=Word(table_address q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(reusable_address_unique s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(table_bytes r=32)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
pose proof(hash_word_alignment k hp End Q)as Al.
assert(Adr:w2n(k+n2w 32)%w=w2n k+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
exists (k+n2w 32)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 32)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq) k 32 b len Buf Seg).
Qed.
End Qz2525.

Module Qz2526.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz80b Qz251d Qz2525 Qz1990 Qz1a6c Qz1a72 Qzd77 Qz12c Qzd Qzb Qz1a9c Qzd6c Qz1e Qz1f27 Qz1d0 Qz1a71 Qz1659 Qzf20 Qzf Qz819 Qza12 Qz15 Qz848 Qz1a0 Qze32.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem hash_history {F}(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->Live origin ->G s ->Live s ->hash_reservations origin s bs tx msg fence first key ->
(forall a,query_words key 32 a ->contained_word key 32 a) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz15.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Live t.
Proof.
intros G Live Ms (_ & (_ & _ & _ & _ & _ & _ & Orig & _) & _) (_ & (_ & Fields) & _)
(prior & (rn & L & N & Cap & D & Tg & R & O & E & Cv) & Pf) Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key /\len=32)).
assert(Rs:runtime_tables_owning s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(bound_row_nth _ _ _ 5%nat (Build_record_table 48 32 32 8) Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields (Build_record_table 48 32 32 8) tab ltac:(cbn;auto 10) Slot)as Gap.
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(owner_jset_rows start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot) Rows ltac:(lia))as Step.
assert(Query:forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->resident_read_key hp r key).
{ intros hp r H A Tr.
pose proof(hash_undo_key s bs tx msg fence first owns tab hp r key Rs (or_intror(conj eq_refl eq_refl)) Q Slot H A Tr)as K0.
pose proof(proj2(resident_tx_key_at s tab key hp r (resident_from_undo s tab key K0) H A (proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite <-A;exact(Query hp r H A Tr)))
as((next & (c & Post) & Bound) & _).
exists next;split;[exists c,L;exact Post|exact Bound].
Qed.
End Qz2526.

Module Qz2527.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz12c Qz1733 Qz170b Qz96 Qzd6c Qzdee Qz281 Qz1e Qz18b8 Qz1607 Qz11b7 Qzf20 Qzf Qz819 Qza12 Qz1a0 Qze6a Qze32 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma owner_region_entry {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns off:
List.In off[16;48;64] ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns log journal_bytes ->
owner_hist s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->gas_cell s tx off=Word tab ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
runtime_tables_owning en bs tx msg fence first owns /\heap_ptr_at en top /\gas_cell en tx off=Word tab /\exists r,table_address r=tab /\truncate_row en top r.
Proof.
intros Field M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(reserved_tables_across_journal s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be (fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+ assert(off<=64)by(cbn in Field;intuition lia).
unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ destruct(O hp rn H N off Field)as(r & Sr & Tr & Far & _).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(truncate_row_raise_bound en hp top r);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp r Tr De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp r b len Tr Seg).
pose proof(Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia.
Qed.
End Qz2527.

Module Qz2528.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz80b Qz21ff Qz251d Qz2525 Qz2309 Qz2167 Qz1990 Qz2527 Qz1a6c Qz1a70 Qz1a82 Qz230a Qz1a7e Qz1a72 Qzd77 Qz12c Qzd Qz1c13 Qzb Qzd6c Qz1e Qz2ef Qz1d0 Qz18d2 Qzdf4 Qzf20 Qzf Qz819 Qz15 Qz848.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem hash_publication {F}(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->Live origin ->G s ->Live s ->hash_reservations origin s bs tx msg fence first key ->
(forall a,query_words key 32 a ->contained_word key 32 a) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz15.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
G t /\preserves_reservations s t bs tx msg fence first /\call_records s t tx msg.
Proof.
intros G Live Ms (_ & (_ & _ & _ & _ & _ & _ & Orig & _) & _) Gs
(prior & (rn & L & N & _ & D & _ & R & O & _) & _) Hash Q PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key /\len=32)).
assert(Rs:runtime_tables_owning s bs tx msg fence first owns)by exact(Hash base Orig).
assert(Own:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz15.entry_call start s t hp log tab key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(owner_region_entry s en bs tx log msg fence first hp next _ rn tab owns 48 ltac:(cbn;tauto)
M Rs H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
pose proof(hash_undo_key en bs tx msg fence first owns tab next r key Pen (or_intror(conj eq_refl eq_refl)) Q Se Hen A Tr)as Undo.
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _
M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
pose proof(beacon_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 48 32 32 8) tab key value rv Me Gen ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate) Se Undo Te Ke Ve Ev)as Gfin.
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)|].
assert(Post:forall extra,runtime_tables_owning s bs tx msg fence first extra ->runtime_tables_owning fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(combine_runtime_regions s bs tx msg fence first extra base Rt R)as Both.
destruct(owner_region_entry s en bs tx log msg fence first hp next _ rn tab both 48 ltac:(cbn;tauto)
M Both H Aln Span Before After ltac:(right;left;left;right;right;right;left;right;split;reflexivity) O N Slot Ge De Be Jf)as(P & _).
destruct(undo_tables en fin bs tx msg fence first (Build_record_table 48 32 32 8) tab key value rv both
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
Me P ltac:(cbn;auto 10) Undo Se Te Ke Ve Ev)as(Fin & _).
exact(runtime_table_restriction fin bs tx msg fence first both extra (fun b len I=>or_introl I) Fin). }
split.
- intros extra Rt;exact(beacon_runtime_frame_only fin t bs tx msg fence first extra Ft(Post extra Rt)).
- pose proof(runtime_table_restriction en bs tx msg fence first owns base (fun b len I=>or_introl I) Pen)as Re.
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 48 32 32 8) tab rv Re (Post base R)
ltac:(cbn;auto 10) ltac:(intros spec [->| ->];cbn;lia) Se Me Te _).
left;exists key,value;auto.
Qed.
End Qz2528.

Module Qz2529.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz13fc Qz309 Qz257 Qz45e Qz1ee Qz465 Qz1e Qz2ef Qza0 Qz30f Qz1d0 Qz822 Qzf Qzafe Qz15 Qz1a0 Qzdfe Qz508 Qz9b.

Open Scope N_scope.

Local Definition empty_account_family (f:mlstring):=
existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].

Import Qz1876.

Example empty_catalog_globals_keys5:
forallb(fun k=>forallb(Qz257.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.

(* Copies keeping bal_idx_stor alongside the four catalog globals. *)
Theorem returning_empty_account_heap_frame_keys5 {F}(start s t:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start empty_sender_call s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n hp ->
evaluate(empty_sender_call,s)=(None,t) ->
exists top,table_heap_frame s t hp top /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:heap_in_range s).
{ exists hp;split;[exact Ptr|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Limit;
assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) B (source_release_marks start M B)
(empty_sender_call,s)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & P & _ & _ & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")_ Run)
as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look.
destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms
ltac:(exists hp;split;[exact Ptr|lia]) Body)as(other & Q & Size & Upper).
assert(Q':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Q).
unfold heap_ptr_at in Q',P;rewrite Q' in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals_keys5 as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C & Key).
exact(run_keeps_key _ _ C (empty_sender_call,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(empty_sender_call_frame s t hp Ms Ptr Limit Run);lia.
Qed.
End Qz2529.

Module Qz252a.
Import Qz9f8 Qz8a6.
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
Import Qz1cd0 Qz2e9 Qz2c1 Qz1f18 Qz1a6c Qz2148 Qz1a82 Qz9cc Qzd Qzb Qz2529 Qz45f Qz45e Qzeba Qz1886 Qz1e Qz95b Qz1abf Qz1abb Qz1d5 Qz1ac1 Qz2ef Qz7ca Qzb1 Qz1d0 Qza0 Qzc41 Qza27 Qz1e3 Qzf Qzafe Qz15 Qz1847.
Import Qz21a1 Qz1935 Qz1a9c Qzd6c Qzd77.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem beacon_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables PL B L O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose (Same:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
refine(catalog_optional bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
(function_body guestFn_get_account)s Ms _ en last key v At GE
(account_key_phase_frame true s en tx key E Phase)(account_block_key_frame_k s en bs key E Block)(Ad _ Addr)Get).
intros x y rv AtW Gx Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' & nib & BG & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_block_read x D Sys
(Qz1e3.reached_trans _ _ _ _ _ _ Path AtW))as Eq.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(beacon_read_witness input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B L O BA Low Sponge Nib (Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib)) Read ltac:(lia)). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof(proj1(proj1 Tb))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _).
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
refine(beacon_read_heap head b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
(path_mapped _ _ _ _ Map Site) Tb PL B L O BA Low H Pt Al Span BG TG _ _ Dom By (fun a _=>Keep a)).
- apply Keys;cbn;tauto.
- intros [];apply Keys;cbn;tauto.
Qed.

Theorem beacon_get_account_live input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t /\Live t.
Proof.
intros D start G Live main Map Sys Path U P Tables (prior & (rn & L & State) & Floor)
PL B A O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
split.
- exact(beacon_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key ret
D Map Sys Path U P Tables PL B ltac:(lia) O BA Low Sponge Order OriginHead Phase Block Addr Run Time).
- destruct(get_account_rows input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L
D (Qz1e3.reached_trans _ _ _ _ _ _ Sys Path) U P Run Time ltac:(lia) B A key Phase Block Addr
(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as(next & (count & Result) & Bound).
exists next;split;[exists count,L;exact Result|exact Bound].
Qed.
End Qz252a.

Module Qz252b.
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
Import Qz1ce9 Qz202f Qz1a82 Qz1724 Qzf1f Qz12c Qzd Qzb Qz17d9 Qz45e Qz136 Qzfc5 Qz11a8 Qzf33 Qze13 Qz19b9 Qz7ca Qzf0e Qz1d0 Qzd81 Qzf Qza12 Qz15 Qz1a0.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma linked_message_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b ->
gas_cell s msg 152=panSem.Word(table_address a) /\gas_cell s msg 160=panSem.Word(table_address b) /\
linked_slot s msg 152 /\linked_slot s msg 160.
Proof.
intros((hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & R) & L).
destruct(rollback_warm_members s hp bound child msg old fresh warm a b _ W Group R L)as(-> & Ta & Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
pose proof(proj2(proj1 Bind))as Wa;pose proof(proj2(proj1 BindB))as Wb.
split;[exact Wa|split;[exact Wb|split;intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-]].
- exists a;exact(conj Wa Ta).
- exists b;exact(conj Wb Tb).
Qed.

Theorem getter_replay input ctxt s0 k sys s t key rv lower bs pl rows n bo arr tx log builder msg fence first child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order s msg ->has_word s(strlit "addr")key ->lookup_key s bs tx key ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->replay_extension s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Order Tables Warm Addr Mode Fr Low Gap St Buf Links Body Reads.
destruct(reads_to_joint s child rec bs pl rows n bo arr tx log builder msg fence first Tables Warm Reads Fr Low Gap St Buf Links)
as(Ix & (e & r & a & b & Fe & _ & _ & (_ & _ & _ & (_ & _ & _ & _ & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap)) & LM) & _).
destruct(account_read_post input ctxt s0 k sys s t key rv e sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Floor Order Ix Addr Mode Fe LM Sp Cap Body)as(((_ & Cache & Idx) & _) & Lt).
destruct(linked_message_rows s bs pl rows n bo arr tx log builder msg fence first e a b LM)as(A & B & _).
destruct(linked_message_rows t bs pl rows n bo arr tx log builder msg fence first e a b Lt)as(A' & B' & Post).
split;[exact(conj Cache(conj Idx Post))|intros i [->| ->];congruence].
Qed.
End Qz252b.

Module Qz252c.
Import Qz9f8 Qz8a6.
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
Import Qz1cd0 Qzd80 Qz2249 Qz252a Qz252b Qz1990 Qz2276 Qz1a6c Qz1a7f Qz2523 Qz2465 Qzd77 Qzf1f Qzd Qz1c13 Qzb Qz45e Qz136 Qzfc5 Qz1eda Qzd6c Qz11a8 Qz1e Qze13 Qz2ef Qz7ca Qzf0e Qz1d0 Qza14 Qz18d2 Qz1e3 Qzf20 Qzf Qz15 Qz1ccd Qz1847.
Import Qz2466 Qz819.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->beacon_reads s bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
separated_block_account_key bs key ->has_word s(strlit "addr")key ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Ls (Cache & Idx & _) PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Addr Fr Rlo Gap St Buf Links Body.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
pose proof(N.le_trans _ _ _ Time End)as Low.
pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[L|H];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key (conj RM(conj Cache Idx)) L)|now left]. }
destruct(key_facts_of_lookup s bs tx key Idx Mode)as(Kp & Kb).
destruct(beacon_get_account_live input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96) key ret
D Map Sys Path U P Gs Ls PL Before After Output Array Floor Sponge Nibble OriginHead Kp Kb Addr Body Low)as(Gt & Lt).
assert(SB:w2n sponge_frontier<=w2n bs)by lia.
pose proof(getter_protected input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first key
D At M RM Kp Addr U P Body Low)as Safe.
destruct(account_records_effect input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Body Low SB key Kp Kb Addr RM)as(_ & Records).
pose proof(getter_replay input ctxt s0 k sys s t key ret lower bs pl rows n bo arr tx log builder msg fence first child rec
D Sys Path U P Time SB Order RM (proj1(proj1(proj2 Gs))) Addr Mode Fr Rlo Gap St Buf Links Body)as Replay.
assert(Both:forall owns,runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len,owns b len ->w2n msg+176<=w2n b ->forall a,contained_word b len a ->memory t a=memory s a)).
{ intros owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt s0 k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR SB key Kp Kb Addr
(witness_tri input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D At U P Body Low SB P88)Body)
as(_ & Post & Frozen).
split;[exact(runtime_table_restriction t bs tx msg fence first O owns (fun b len I=>or_introl I) Post)|].
intros b len Owner L a W;apply Frozen;split.
- destruct Rt as(_ & _ & _ & _ & _ & _ & _ & B & T & Fm & _);unfold contained_word in W;lia.
- exists b,len;exact(conj(or_introl Owner)W). }
exact(conj(conj Gt(conj Lt(conj Safe(conj (fun owns Rt=>proj1(Both owns Rt))(conj Records Replay)))))
(fun owns Rt=>proj2(Both owns Rt))).
Qed.
End Qz252c.

Module Qz252d.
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
Import Qz2191 Qz1990 Qzd77 Qz170b Qz1937 Qzd6c Qzf Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* First account for writes to the low hashing workspace with the old
   heap frontier, then advance the frontier without changing memory. *)
Lemma hash_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top:
let builder:=BuilderKeyBuffer buf in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
globals t=globals s |+ (strlit "heap_ptr",ValWord top) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W (prior & (rn & L & Facts) & Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,heap_ptr_at s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(heap_fold s hp p H P)in High;exact(W a Low High). }
destruct(beacon_interval_rows s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Before After (fun _ _=>eq_refl)(fun _ _=>eq_refl) D B (fun p a P Low High _=>Keep p a P Low High)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Post) & Floor).
- exists next;split;[exists count,L;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(floored_live_heap u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Lu _ _ _ _ Before After).
1:constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|
rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
all:rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz252d.

Module Qz252e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzb Qz101 Qz136 Qz1c2d Qz428 Qz1e Qz1ea8 Qz1dd Qz1d0 Qz754 Qza0 Qz822 Qzf Qz1ea1 Qz1a0 Qzc7 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Theorem hash_before_updates {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
globals en=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qza0.state_frame t=Qza0.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Gu:globals u=globals c)by(exact(keccak_call_globals c u _ _ (path_code _ _ (proj1 M)_ _ At) Hash)).
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,Gu;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ rewrite Ge,Gu;exact G.
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.
End Qz252e.

Module Qz252f.
Import Qz96.
Import Qz45e Qz1a61.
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
Import Qz80b Qz21ff Qz252d Qz252e Qz251d Qz1990 Qz1a6c Qz2148 Qz1a82 Qzd77 Qzd Qzb Qz186a Qz170b Qzd6c Qz428 Qz1e Qz2ef Qz1d0 Qza0 Qzf20 Qzf Qz819 Qz1ea1 Qz9b.
Import Qz2466.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.


Theorem hash_entry (s t:state 64 F)ptr len key st pad frontier ret:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\G en /\Live en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_words s en bs tx msg fence first /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(beacon_read_heap head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia) Output Array Floor H Top Align ltac:(lia) _ _ _ _ D B _).
5:{ intros a [Lo|[E|(_ & _ & Sfront & _)]] EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
- apply W;[lia|now left]. }
all:try intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L;apply Band;lia).
pose proof(hash_live s en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) hp next
Before After H Align ltac:(lia) Gl D B Above Ls)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))
H Top Align Span Gl D B Above)as(P & C & R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj (setter_words_heap s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Code.
- unfold has_word;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold contained_word.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(heap_fold s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End Qz252f.

Module Qz2530.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import extra.
Import Parameters.
Import Qz12c Qzd Qz1ea0 Qz1ea2 Qzb Qz96 Qz136 Qz953 Qz314 Qz1e Qz2ef Qz1ea5 Qzb1 Qz1dd Qz1d0 Qz754 Qza0 Qz822 Qz1e3 Qzf Qz1ea3 Qz1ea1 Qz1a0 Qzdfe Qz1194 Qzc7 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Local Definition copy_a:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].


Theorem code_account_globals {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & Gc & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(ProofBatch0088.Qz1ea0.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
rewrite Gc,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem setter_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice_high s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back & Hi).
assert(HS:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(mapped_preserved _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm G(fun a0 A0=>Hi a0 ltac:(lia)) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(code_account_globals c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back & Hi).
eapply(Same fin);[exact(mapped_preserved _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame Keys Hi Pc) Exec).
Qed.
End UpdatesHigh.
End Qz2530.

Module Qz2531.
Import Qz45e Qz1a61.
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
Import Qz80b Qz252f Qz1990 Qz1a6c Qz2523 Qz2530 Qzd77 Qz12c Qzd Qzb Qzd6c Qz428 Qz1e Qz2ef Qz1d0 Qza14 Qza0 Qz1e3 Qzf Qz819 Qz1ea1.
Import Qz2466 Qzdfe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.




Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(function_body guestFn_set_code).

Local Abbreviation WordsKept:=(fun x y:state 64 F=>setter_words x y bs tx msg fence first).
Theorem setter_rule_with (Q:state 64 F->state 64 F->Prop)
(Lift:forall x y,WordsKept x y ->Q x y)
(Join:forall x y z,Step x y ->Q x y ->Q y z ->Q x z) (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\Q x y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\Q x y) ->
Step s t /\Q s t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Publish Account.
destruct(hash_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & R & High & Preserved & Updates & Back).
pose proof(setter_hash_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>Progress s x hp /\Q s x).
assert(Next:forall x y,I x ->Step x y /\Q x y ->I y).
{ intros x y (Px & X) (E & Y).
exact(conj(setter_advance head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(Join s x y(proj1 Px)X Y)). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- apply Lift;intros owns Rt b size O L a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates (conj Initial(Lift s en Preserved))).
- intros x (((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ apply Lift;apply(setter_words_heap x y bs tx msg fence first p (table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Publish x y v tab desc hp Site Mx (proj1 Px) Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Account b x y v hp Which Site Mx (proj1 Px) (Inh key Key) Body Ty)). }
destruct(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)as((Eff & _) & Last);auto.
Qed.



End Rule.
End Qz2531.

Module Qz2532.
Import Qz9f8 Qz8a6.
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
Import Qz1cd0 Qz2e9 Qz2c1 Qz2361 Qz1990 Qz1a6c Qz2148 Qz24b9 Qz2359 Qz1a82 Qz1d89 Qz9cc Qzd77 Qzd Qzb Qz2529 Qz45f Qz45e Qz1935 Qzd6c Qzeba Qz1886 Qz1e Qz95b Qz1d5 Qz2ef Qz7ca Qzb1 Qz1d0 Qza0 Qzc41 Qza27 Qz205c Qz1e3 Qzf Qzafe Qz15 Qz1847.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem resident_get_account_live input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t /\Live t.
Proof.
intros D start State Live main Map Sys Path U P Initial Rows PL B After O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(L:w2n log<=w2n tx)by lia.
set(G:=fun z=>State z /\Live z).
assert(Tables:G s)by exact(conj Initial Rows).
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (A & B0);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a b E A).
- exact(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo a b E B0). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
destruct GE as(GE & prior & (rn & layout & Facts) & Bound).
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
split.
2:{ pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct(resident_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo layout
D (Qz1e3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) ltac:(lia) B After key Tx Bs (Ad _ Addr)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Result) & Limit).
exists next;split;[exists count,layout;exact Result|exact Limit]. }
refine(resident_catalog_optional bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
(function_body guestFn_get_account)s Ms _ en last key v At GE
Tx Bs (Ad _ Addr)Get).
intros x y rv AtW Gx Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' & nib & BG & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_block_read x D Sys
(Qz1e3.reached_trans _ _ _ _ _ _ Path AtW))as Eq.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(beacon_read_witness input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B L O BA Low Sponge Nib (Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib)) Read ltac:(lia)). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Tb & prior & (rn & layout & Facts) & Bound).
pose proof(proj1(proj1 Tb))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _).
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
split.
2:{ destruct(rows_heap_step b u hp next bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo layout
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After)
as(endp & (count & Result) & Limit).
exists endp;split;[exists count,layout;exact Result|exact Limit]. }
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
refine(beacon_read_heap head b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
(path_mapped _ _ _ _ Map Site) Tb PL B L O BA Low H Pt Al Span BG TG _ _ Dom By (fun a _=>Keep a)).
- apply Keys;cbn;tauto.
- intros [];apply Keys;cbn;tauto.
Qed.
End Qz2532.

Module Qz2533.
Import Qz9f8 Qz8a6.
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
Import Qz22cc Qz252b Qz1990 Qz1a6c Qz202f Qz1a7f Qz2532 Qz2467 Qz2523 Qz252c Qz2466 Qzd77 Qzf1f Qzd Qzb Qz45e Qz136 Qzfc5 Qz1eda Qzd6c Qz1e Qze13 Qz7ca Qzf0e Qz1d0 Qza14 Qzf20 Qzf Qz15 Qz1847.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem readable_setter_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->beacon_reads s bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->has_word s(strlit "addr")key ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Ls Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order
[Sep|Held] Addr Fr Rlo Gap St Buf Links Body.
- exact(setter_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret
D Map Sys Path U P Time Gs Ls Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Addr Fr Rlo Gap St Buf Links Body).
- pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as Tables.
pose proof(proj1(proj1(proj2 Gs)))as Warm.
destruct(created_key_reads s bs tx msg fence first key Held (proj1(proj2 Reads)))as(Tk & Bk).
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct(resident_get_account_live input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96) key ret
D Map Sys Path U P Gs Ls PL Before After Output Array Floor Sponge Nibble OriginHead Tk Bk Addr Body ltac:(lia))as(Gt & Lt).
destruct(reads_to_joint s child rec bs pl rows n bo arr tx log builder msg fence first Tables Warm Reads Fr Rlo Gap St Buf Links)
as(Ix & (e & r & a & b & Fe & _ & _ & (_ & _ & _ & (_ & _ & _ & _ & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap)) & LM) & _).
destruct(resident_setter_post input ctxt s0 k sys s t key ret e sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Path U P Time ltac:(lia) Order Ix Addr Tk Bk (proj2(proj1(proj2 Gs))) Fe LM Sp Cap Body)
as(((_ & Cache & Idx) & _) & (ra & rb & Lt') & Slots & Safe & Pres & Records & Words).
refine(conj(conj Gt(conj Lt(conj Safe(conj Pres(conj Records _)))))Words).
intros _;exact(conj(conj Cache(conj Idx(proj2(proj2(linked_message_rows t bs pl rows n bo arr tx log builder msg fence first e ra rb Lt')))))Slots).
Qed.
End Qz2533.

Module Qz2534.
Import Qz9f8 Qz8a6.
Import Qz45e Qz1a61.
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
Import Qz80b Qz1990 Qz1a6c Qz251a Qz2523 Qz252c Qz2531 Qz12c Qzd Qzb Qz45e Qz136 Qz1eda Qzd6c Qz428 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qza14 Qz1e3 Qzf Qz819 Qz15 Qz1847.
Import Qz2466.
Import Qz22cc Qz2533.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_writers input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab desc hash,reached main sys(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->
(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\setter_words x y bs tx msg fence first) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->setter_child x child rec bs tx msg).
{ intros x h ((_ & _ & Safe & _ & _ & Replay) & _);exact(setter_child_frame s x child rec bs tx msg Fr Safe Replay Child). }
refine(setter_rule_with head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor (fun a b=>setter_words a b bs tx msg fence first) (fun _ _ W=>W) _ s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body (N.le_trans _ _ _ Time End) _ _).
- intros a b c (_ & _ & _ & Pres & _);exact(setter_words_trans a b c bs tx msg fence first Pres).
- intros x y v tab desc h Hit Mx Px.
exact(Publish x y v tab desc h (reached_trans _ _ _ _ _ _ Path Hit) Mx Px (Keep x h Px)).
- intros b x y v h Which Hit Mx Px Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(created_key_keep s x bs tx msg fence first key Pass K)]. }
exact(readable_setter_get_account input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End Qz2534.

Module Qz2535.
Import Qz9f8 Qz8a6.
Import Qz45e Qz1a61.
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
Import Qz2526 Qz2528 Qz1990 Qz2519 Qz1a6c Qz251a Qz2523 Qz2465 Qz2534 Qzd Qzb Qz45e Qz136 Qz1eda Qzd6c Qz428 Qz1e Qze13 Qz7ca Qz1d0 Qz1e3 Qzf Qz15 Qz1847.
Import Qz2466.
Import Qz22cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_commit input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
refine(setter_writers input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ Commit).
intros x y v tab desc hash Site Mx ((Gx & Lx & _) & Hash) _ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(hash_publication start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(hash_history start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
Qed.
End Qz2535.

Module Qz2536.
Import Qz9f8 Qz8a6.
Import Qz45e Qz1a61.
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
Import Qz12c Qz1990 Qz2519 Qz1a6c Qz251a Qz2523 Qz2465 Qzd Qzb Qz45e Qz136 Qz1eda Qzd6c Qz428 Qz1e Qze13 Qz7ca Qz1d0 Qz1e3 Qzf Qz15 Qz1847.
Import Qz2524 Qz2535 Qz21ff Qz1a70.
Import Qz2466.
Import Qz22cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached main sys(function_body guestFn_jset)x ->
mapped x ->G x ->Live x ->setter_child x child rec bs tx msg ->
(separated_block_account_key bs key \/created_key x bs tx msg fence first key) ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
G y /\Live y /\preserves_reservations x y bs tx msg fence first /\call_records x y tx msg) ->
(forall x y v,reached main sys(function_body guestFn_destroy_storage)x ->
mapped x ->G x ->Live x ->setter_child x child rec bs tx msg ->
evaluate(function_body guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Journal Destroy.
refine(setter_commit input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me ((Ge & Le & _ & ToEntry & _) & _) Ce Ke Run _.
assert(Keep:forall x,Step en x ->setter_child x child rec bs tx msg).
{ intros x (_ & _ & Safe & _ & _ & Replay);exact(setter_child_frame en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(created_key_keep en x bs tx msg fence first key ToJournal
(created_key_keep s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(Journal x y v tab value Here Mx Gx Lx(Keep x Sx)Ready Slot T K V Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval)as(Safe & Replay & Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
exact(Destroy x y v (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx(Keep x Sx)Eval).
Qed.
End Qz2536.

Module Qz2537.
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
Import alignment.
Import asm.
Import Qzd80 Qz1a8e Qz12c Qze6d Qzd Qzb Qz170d Qz1742 Qz17d7 Qz1709 Qz17cc Qz1731 Qz1733 Qz1734 Qz1730 Qz1791 Qz1963 Qz170b Qz1795 Qz1a9c Qz96 Qze35 Qzd6c Qzdec Qz162e Qz1f20 Qz1744 Qz281 Qz1bd Qz1e Qze02 Qz2ef Qz1d0 Qzf0f Qz1a71 Qz162f Qz1607 Qz1f25 Qz11b7 Qzdff Qzd81 Qz171c Qzf Qz819 Qz123c Qza12 Qzf8b Qz15 Qz848 Qz1a0 Qza0c Qz165a Qze6a Qze32 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem query_owner_keys {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->read_query hp r key ->
apart_from(fun b n0=>b=log /\n0=journal_bytes)r ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->c<=journal_capacity ->
retained_journal_keys s log c hp r ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
exists stop r',heap_ptr_at t stop /\w2n hp<=w2n stop /\table_address r'=table_address r /\truncate_row t stop r' /\
retained_journal_keys t log c stop r' /\apart_from(fun b n0=>b=log /\n0=journal_bytes)r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split.
{ destruct JK as[High|Res].
- destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret
Tables Member Field R H Al Limit (or_introl(or_intror High)) M T K V Run)as(_ & _ & _ & _ & _ & _ & _ & Post & _).
exact Post.
- exact(runtime_resident_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit Res M T K V Run). }
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off I Off;unfold gas_cell;apply(separated_row_set_word s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
exists log,journal_bytes;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(apart_as_segments _ r)Away log journal_bytes(conj eq_refl eq_refl)).
- unfold contained_word;rewrite frame_slot_offset by lia;destruct Off as[->| ->];lia. }
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(read_result s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(widen_truncate_row t hp stop r(proj1 Span)Same)|]]]].
split;[exact(retained_keys_transport s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>journal_key_region_grow hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(retained_keys_transport s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame
(fun k Rg=>journal_key_region_relocate t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(apart_relocated t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(apart_relocated t X r hp stop ns ord AX BX Grown).
Qed.
Theorem query_owner_fwd {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first c rv off key value:
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n c<=journal_capacity ->
FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] ->
(forall hp r,heap_ptr_at en hp ->gas_cell en tx off=Word(table_address r) ->truncate_row en hp r ->
read_query hp r key) ->
has_word en(strlit "t")(theWord(gas_cell en tx off)) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->mapped en ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\owner_hist fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Ioff RQ T0 K V Me Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp c H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(T:has_word en(strlit "t")(table_address r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+journal_bytes<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(owner_in_items en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->
contained_word base bytes a ->memory fin a=memory en a).
{ intros base bytes a B1 B2 B3 Out Cell;apply(separated_row_set_word en fin hp r key value rv a(proj1 Tr)H Lim Me T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->gas_cell fin tx o0=gas_cell en tx o0).
{ intros o0 O;unfold gas_cell;destruct(Bnd tx 72 Otx)as(L1 & L2 & L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(apart_as_segments _ r)ApO tx 72 Otx)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->gas_cell fin(journal_slot log i)o0=gas_cell en(journal_slot log i)o0).
{ intros i o0 I Oo;unfold gas_cell;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
apply(FS log journal_bytes);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(apart_as_segments _ r)Ap log journal_bytes(conj eq_refl eq_refl))|].
unfold contained_word;rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia. }
destruct(query_owner_keys en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields
(match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end)
r hp key value rv(w2n c)Rw ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)
ltac:(cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)
Tr H Al Lim(RQ hp r H Sr Tr)Ap Low LogHp Cap Hist Me T K V Run)
as(Rf & stop & r' & Pst & Grow & Ida & Tf & Kf & ApJ' & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(heap_fold fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp c H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(owner_in_items en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(tx_owner_rows en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(owner_addr_distinct en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+ apply(widen_truncate_row fin hp stop r2 Grow).
apply(truncate_row_segments en fin hp r2 Tr2 Dfin Bfin).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(FS b len x Lb Ln Eb(proj1(apart_as_segments _ r)A12 b len Seg)Cell).
+ split;[exact Ap2|].
refine(retained_keys_transport en fin log(w2n c)(w2n c)hp stop r2 r2(N.le_refl _)eq_refl _
(fun k Rg=>journal_key_region_grow hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
Theorem query_owner_reloc {F}(s t:state 64 F) r hp key value ret:
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
read_query hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r',heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row t stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(read_result s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _)))))));
[exact(widen_truncate_row t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));
intros X AX BX;exact(apart_relocated t X r hp stop ns ord AX BX Grown).
Qed.
Theorem query_jset_rows {F}(start s t:state 64 F) off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz15.entry_call start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.In off[16;48;64] ->leaf_table_slot s tx off tab ->P s ->
w2n log+journal_bytes<=w2n tab ->
(forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
read_query hp r key) ->P t /\(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & Pfloor).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
assert(W:rollback_live_w s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)
by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(rollback_owner_directory false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c & _ & Nt & Capt & Dt & Tgt).
destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & _ & _ & _ & H0 & _ & Jl & Jc & _).
pose proof(heap_fold s hp h0 H H0)as ->.

assert(Fit1:w2n rn+1<dimword 64)by(change journal_capacity with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r & Sr & Trw & Apl & _).
assert(Ar:table_address r=tab)by(destruct Slot as(_ & Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query.
destruct(jset_records_with_arguments Qz15.entry_call start s t hp log rn tab ret M H Lim ltac:(lia) Jl Jc N T Al At Run)
as(_ & _ & _ & _ & _ & _ & Room & _).
set(Q:=fun u:state 64 F=>(runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\owner_hist u tx log) /\
exists stop r',heap_ptr_at u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row u stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx & Ox) & stop & r1 & Px & Ax & Sx & E1 & E2 & E3 & Tx1 & Apx).
split;[split;[exact(rt_same x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(hist_eqs x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(truncate_row_data x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold heap_ptr_at;rewrite Gg;exact Px. }
destruct(jset_hist_actual_gen Q Qz15.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)
as((Rt & Ot) & stop & r' & Pt & At' & Span & Ea & Eb & Es & Rd0 & ApT).
{ intros en u v OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.

assert(Tre:truncate_row en top0 r).
{ apply(truncate_row_raise_bound en hp top0 r);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(Apl log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Tn':has_word en(strlit "t")(table_address r))by(rewrite Ar;exact Tn).
assert(QueryEn:read_query top0 r key)by(destruct Query as[Hi|Res];[now left|right;exact(widen_resident_read_key hp top0 r key Res(proj1 S0e))]).
assert(SlotEn:gas_cell en tx off=Word(table_address r)).
{ destruct(transaction_journal_index off Ioff)as(i & spec & S & Off & _).
pose proof(owner_cell_kept s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After
(List.nth_error_In _ _ S)OldEn)as Keep.
change(gas_cell en tx(record_offset spec)=gas_cell s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=journal_capacity)by(rewrite w2n_add_small by exact Fit1;lia).
apply(query_owner_fwd en u bs pl rows n bo arr tx log builder msg fence first (rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(heap_fold en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(reusable_address_unique en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(query_owner_reloc en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)
as(stop & r1 & P1 & A1 & S1 & E1 & E2 & E3 & T1 & Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n heap_limit)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
pose proof Rt as(h2 & o2 & f2 & w2 & Lay2).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & Gb2 & Gt2 & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Gb1 & Gt1 & _).
assert(Tr:has_word s(strlit "t")(table_address r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(jset_group_frame Qz15.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(rt_member_replace3 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span
ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt
Kt
Ea Eb Es Rd ApT)as(_ & Et).
split.
2:{ exact(jset_owned_words Qz15.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L
Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End Qz2537.

Module Qz2538.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f27 Qz174a Qz15 Qzf Qzd Qz1d0 Qz1e Qzb Qza0 Qz1dd Qz822 Qzc7 Qz136 Qz163f Qz1640 Qz1bd Qz1a0 Qz9b Qzd81 Qz170b Qz12c Qzd6c Qzf0f Qzc45 Qz89e Qza0c Qza12 Qz80b Qz817 Qze32 Qz80c Qz1c0 Qz848 Qz30f Qz1659.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma older_row_query {F}(s:state 64 F)hp r key:
truncate_row s hp r ->w2n key+table_bytes r+7<=w2n(table_address r) ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r).
Proof.
intros ((Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & _) & _) Bound.
pose proof Lay as((Low & NR & _) & KL & _).
split;[apply query_below_header;lia|split;[lia|]].
eapply query_before_arrays;[exact Lay|apply query_below_header;lia|lia].
Qed.
End Qz2538.

Module Qz2539.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz21ff Qz2309 Qz2167 Qz1990 Qz2527 Qz1a6c Qz2537 Qz1a8f Qz1a8e Qz1a70 Qz1a82 Qz230a Qzd77 Qz12c Qzd Qz1c13 Qzb Qz1a9c Qz1eda Qzd6c Qz1e Qz2ef Qz1d0 Qzf0f Qz18d2 Qzdf4 Qz1659 Qzf20 Qzf Qza12 Qz2538 Qz15 Qz848 Qz1a0 Qz118b Qze32.
Import Qz22cc Qz89e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma account_query {F}(s:state 64 F)bs tx msg fence first owns tab hp r key:
runtime_tables_owning s bs tx msg fence first owns ->
transaction_fields_after_record s tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->
gas_cell s tx 16=Word tab ->heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
read_query hp r key.
Proof.
intros (h & old & fresh & warm & Ptr & _ & _ & Gap & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Fields Sep Slot H E Tr.
destruct(bound_row_nth _ _ _ 1%nat (Build_record_table 16 20 24 32) Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(gas_cell s tx 16=Word(table_address q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(reusable_address_unique s hp h);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(table_bytes r=20)in Width.
destruct Sep as[[Early|High]|Held].
3:{ right;refine(created_key_row s bs tx msg fence first key (Build_record_table 16 20 24 32) hp r
Held ltac:(cbn;auto 10) eq_refl _ H (proj1 Tr)).
rewrite E;exact Slot. }
- right;apply(older_row_query s hp r key Tr).
pose proof(Fields (Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10) Slot);rewrite E,Width;lia.
- left;now rewrite Width.
Qed.

Theorem account_publication {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->G s ->Live s ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz15.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
G t /\Live t /\preserves_reservations s t bs tx msg fence first /\call_records s t tx msg.
Proof.
intros G Live Ms Gs
(prior & (rn & L & N & C & D & Tg & R & O & E & Cv) & Pf) Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0 & _ & fresh0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(bound_row_nth _ _ _ 1%nat (Build_record_table 16 20 24 32) Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields (Build_record_table 16 20 24 32) tab ltac:(cbn;auto 10) Slot)as Gap.
destruct(query_jset_rows start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot) Rows ltac:(lia)
(fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))
as((last & (c & PostLive) & Bound) & _).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz15.entry_call start s t hp log tab key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(owner_region_entry s en bs tx log msg fence first hp next _ rn tab base 16 ltac:(cbn;tauto)
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _
M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
assert(Entries:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(combine_runtime_regions s bs tx msg fence first extra base Rt R)as Both.
pose proof(proj1(owner_region_entry s en bs tx log msg fence first hp next _ rn tab both 16 ltac:(cbn;tauto)
M Both H Aln Span Before After ltac:(right;left;left;right;right;right;left;right;split;reflexivity) O N Slot Ge De Be Jf))as Entry.
exact(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I) Entry). }
assert(Key:separated_block_account_key bs key \/created_key en bs tx msg fence first key).
{ destruct Sep as[Early|Held];[now left|right].
refine(created_key_keep s en bs tx msg fence first key _ Held).
exact Entries. }
assert(Undo:query_tx_key en tab key).
{ exists next,r;exact(conj Hen(conj A(conj Tr(account_query en bs tx msg fence first base tab next r key Pen
(proj2(proj1(proj2 Gen))) Key Se Hen A Tr)))). }
pose proof(beacon_query_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 16 20 24 32) tab key value rv Me Gen ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate) Se Undo Te Ke Ve Ev)as Gfin.
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)|].
split;[exists last;split;[exists c,L;exact PostLive|exact Bound]|].
assert(Post:forall extra,runtime_tables_owning s bs tx msg fence first extra ->runtime_tables_owning fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(combine_runtime_regions s bs tx msg fence first extra base Rt R))as P.
destruct(query_tx_tables en fin bs tx msg fence first (Build_record_table 16 20 24 32) tab key value rv both
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
Me P ltac:(cbn;auto 10) Undo Se Te Ke Ve Ev)as(Fin & _).
exact(runtime_table_restriction fin bs tx msg fence first both extra (fun b len I=>or_introl I) Fin). }
split.
- intros extra Rt;exact(beacon_runtime_frame_only fin t bs tx msg fence first extra Ft(Post extra Rt)).
- pose proof Pen as Re.
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 16 20 24 32) tab rv Re (Post base R)
ltac:(cbn;auto 10) ltac:(intros spec [->| ->];cbn;lia) Se Me Te _).
left;exists key,value;auto.
Qed.
End Qz2539.

Module Qz253a.
Import Qz9f8 Qz8a6.
Import Qz45e Qz1a61.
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
Import Qz12c Qz1990 Qz2519 Qz1a6c Qz251a Qz2523 Qz2465 Qzd Qzb Qz45e Qz136 Qz1eda Qzd6c Qz428 Qz1e Qze13 Qz7ca Qz1d0 Qz1e3 Qzf Qz15 Qz1847.
Import Qz2524 Qz2535 Qz21ff Qz1a70.
Import Qz2536 Qz2539.
Import Qz2466.
Import Qz22cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_clear input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached main sys(function_body guestFn_destroy_storage)x ->
mapped x ->G x ->Live x ->setter_child x child rec bs tx msg ->
evaluate(function_body guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(setter_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ Destroy).
intros x y v tab value Site _ Gx Lx _ Ready Slot T K V Eval.
exact(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Site)Eval).
Qed.
End Qz253a.

Module Qz253b.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e81 Qzd6e Qzd Qz257 Qz342 Qz9af Qzd02 Qz9b0 Qz9fa Qz1dd Qz1dcb Qz1d0 Qz1e3 Qzf Qz15 Qza01 Qz84f.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1e80.
Theorem clear_storage_key input ctxt s0 k en p u bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_destroy_storage) en ->reached (function_body guestFn_destroy_storage) en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n log.
Proof.
intros D start Root Local Bs Ts Journal Pos;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(j & Lo & Hi & J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct journal_globals_fixed as((JStable & JK) & _).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs JStable Full)),J in Journal;injection Journal as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End Qz253b.

Module Qz253c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz9a8 Qz505 Qz12c Qzd Qz17be Qzb Qz9a7 Qz248 Qz1190 Qz487 Qz1e Qze13 Qz957 Qz959 Qz2ef Qz95a Qz1dd Qz30f Qzec4 Qz1d0 Qz1ec6 Qza1 Qzf Qza01 Qz1ece Qz84f Qz1e2 Qz190b.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qz957.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||key_call f.
Local Definition storage_mark(p:prog 64):bool:=
match p with Call(Some(None,None))f
[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&
bool_decide(k=strlit "k") &&bool_decide(v=n2w 1)
| _=>false end.

Local Lemma mark_shape p:storage_mark p=true ->p=mark_read_call 24 "k".
Proof.
intro Mark;unfold storage_mark in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
repeat rewrite andb_true_iff in Mark.
destruct Mark as[[[[F G]O]K]V];apply bool_decide_spec in F,G,O,K,V;subst;reflexivity.
Qed.
Local Definition prefix_leaf (p:prog 64):=storage_mark p||arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Lemma quiet_statement {F}(s t:state 64 F) f args r:
code s=guest_table ->evm_quiet_fn f=true ->
evaluate(Call(Some(None,None))f args,s)=(r,t) ->launch_flow r ->r=None.
Proof.
intros C Q E Flow.
destruct r as[[| | | |ret|tag payload|event]|];try contradiction;try reflexivity.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ args)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[v|]u];[destruct v|];try discriminate E.
destruct(negb _);discriminate E.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(evm_free_sound (Call(Some(None,None))f args,s)C ltac:(change(evm_quiet_fn f && true=true);now rewrite Q) _ _ E payload eq_refl).
Qed.

Theorem clear_rule {F}(en out:state 64 F)bs tx result(P:state 64 F->Prop):
mapped en ->storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x y v,reached clear_storage en storage_key x ->mapped x ->P x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(storage_key,x)=(Some(panSem.Return v),y) ->P y) ->
(forall x y,mapped x ->P x ->has_word x(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",x)=(None,y) ->P y) ->
(forall x y v tab k,reached clear_storage en (function_body guestFn_jdel)x ->mapped x ->P x ->
gas_cell en tx 32=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")k ->
evaluate(function_body guestFn_jdel,x)=(Some(panSem.Return v),y) ->P y) ->
evaluate(clear_storage,en)=(Some(panSem.Return result),out) ->P en ->P out.
Proof.
intros Map Order Key Ts Same MakeKey MarkRow Delete Body Seed.
destruct(returning_storage_clear_cut en out result(proj1 Map)Body)
as[Early|(caller & x & last & value & At & Seen & Entry & Eval & Exit)].
{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _);exact(Same en out Early D B Seed). }
destruct(clear_storage_delete_operands en x tx(proj1 Map)Seen Ts)as(tab & k & _ & Field & Table & Operand).
refine(Same last out(f_equal(@memory_globals F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Delete x last value tab k Seen(path_mapped _ _ _ _ Map Seen)
(Same caller x(f_equal(@memory_globals F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)_)Field Table Operand Eval)).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site storage_clear_delete_call=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en storage_clear_delete_call caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
unfold prefix_leaf in Good;apply orb_true_iff in Good as[Eq|Good].
{ apply mark_shape in Eq;subst p.
assert(N:r=None)by(exact(quiet_statement s t (strlit "htab_set") _ r (path_code _ _ (proj1 Map) _ _ Visit)
(proj1(proj2(proj2 clear_prefix_decls))) Run Flow)).
subst r;refine(MarkRow s t (path_mapped _ _ _ _ Map Visit) Live _ Run).
exact(clear_storage_mark_uses_key_buffer en s _ [record_table_load(strlit "ts")24;Var Local(strlit "k");panLang.Const(n2w 1)]
_ (proj1 Map) Key Fit Visit ltac:(split;reflexivity)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[Read|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
exact(MakeKey z t ret Entered(path_mapped _ _ _ _ Map Entered)(Same s z eq_refl eq_refl eq_refl Live)Installed Run).
Qed.
End Qz253c.

Module Qz253d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2466 Qz12c Qzf0f Qzd81 Qz819 Qza12 Qz848 Qz1a0 Qzd7b Qz89e.
Open Scope N_scope.

Lemma setter_words_tx {F}(s t:state 64 F)bs tx msg fence first hp spec r:
heap_ptr_at s hp ->List.In spec tx_rows ->
gas_cell s tx (record_offset spec)=Word(table_address r) ->reusable_instance_ready s hp r ->
(forall (b:word 64) len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n msg+176<=w2n b ->
(forall c k,instance_segments r c k ->segment_apart b len c k) ->
forall a,contained_word b len a ->memory t a=memory s a) ->
setter_words s t bs tx msg fence first.
Proof.
intros H Tin Slot Ready Keep owns
(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds)
b len Own Low.
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd & Clear).
assert(item=r)by(apply(reusable_address_unique s hp hp item r Rd Ready);congruence).
subst item;destruct(Bounds b len Own)as(Lo & Sz & Roof).
exact(Keep b len Lo Sz Roof Low (fun c k=>Clear b len c k Own)).
Qed.
End Qz253d.

Module Qz253e.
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
Import Qzd80 Qz1f19 Qz22ae Qz1990 Qz1a6c Qz1a7f Qz1a70 Qz2523 Qz2465 Qz1f2b Qzd77 Qz12c Qzd Qz1b8 Qz96 Qzd6c Qz1210 Qz1e Qze13 Qzf Qz819 Qza01 Qz84f Qz1a0.
Import Qz2466 Qz253d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem clear_buffer {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\
gas_cell t tx 32=gas_cell s tx 32 /\setter_words s t bs tx msg fence first.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) PL After Bo Arr Floor (Lo & Hi) Gap Key Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(storage_key_range s t (block_key_address bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(builder:=BuilderKeyBuffer buf).
pose proof(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M Gs PL Lo Gap ltac:(lia) Bo Arr Floor Gl D B W)as Gt.
destruct(key_buffer_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Lo Gap After Gl D B W
(ex_intro _ prior(conj(ex_intro _ rn Facts)Pf)))as(next & (count & Post) & Bound).
assert(T:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r & b & len & I & S & C)]]];apply W;unfold contained_word in C;try lia.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold segment_apart in Away;lia. }
split;[|split].
2: { unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia. }
2: { intros owns Rt b len O Lb a C;apply W;unfold contained_word in C;lia. }
refine(conj Gt(conj _(conj _(conj _(conj _ _))))).
- exists next;split;[exists count,L;exact Post|exact Bound].
- apply setter_full;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
- exact(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
T Al (conj(N.le_refl _)Lim) ltac:(now rewrite Gl) ltac:(now rewrite Gl) D B Keep).
- exact(key_buffer_records s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
- intros Reads;split.
+ refine(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay T(N.le_refl _)D B Reads _).
intros a C;apply Keep;destruct C as[C|[C|[C|(r & b & len & I & _ & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;auto.
+ intros i I;unfold gas_cell;apply W;destruct I as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz253e.

Module Qz253f.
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
Import Qz12c Qz1990 Qz2519 Qz1a6c Qz251a Qz2523 Qz2465 Qzd Qzb Qz45e Qz136 Qz1eda Qzd6c Qz428 Qz1e Qze13 Qz7ca Qz1d0 Qz1e3 Qzf Qz15 Qz1847.
Import Qz2524 Qz2535 Qz21ff Qz1a70.
Import Qz2536 Qz2539.
Import Qz253b Qz253c Qz253a Qza01 Qz84f Qza1 Qz2ef.
Import Qz253e Qz9a8.
Import Qz2466.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation clear := (function_body guestFn_destroy_storage).

Theorem clear_effects input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Write:=fun x y=>Step x y /\gas_cell y tx 32=gas_cell x tx 32 /\setter_words x y bs tx msg fence first in
mapped s ->reached Qz15.entry_call start clear s ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->storage_key_order bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
(forall x y,mapped x ->G x ->Live x ->has_word x(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",x)=(None,y) ->Write x y) ->
(forall x y v tab key,reached Qz15.entry_call start(function_body guestFn_jdel)x ->
mapped x ->G x ->Live x ->gas_cell x tx 32=Word tab ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->
evaluate(function_body guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live Step Write M Site Gs Ls PL Before After Output Array Floor Order Body Mark Delete.
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(clear_storage_key input ctxt s0 k s clear s bs tx log D Site (reached_root _ _) Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(setter_words_trans s x y bs tx msg fence first (proj1(proj2(proj2(proj2 A)))) Wx Wy))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros owns Rt b len O L a C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(clear_buffer head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After Output Array Floor Order Gap K Run))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx (eq_trans Eq Sl) T K Run))).
- exact(Lift s M(conj(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl (fun _ _ _ _ _ _ _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End Qz253f.

Module Qz2540.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz848 Qz1a0 Qz1bd Qz819 Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz819.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qza01.
Import Qza12 Qzd7b.
Import Qze32 Qzd80.

Import Qz116b.
Import Qze6d Qzf0f Qze6a.
Import Qz84d.
Import Qzc45.
Import Qz1170.
Import Qz1210 Qz819.
Import Qz17d9.
Import Qz1a7f Qzdff Qzd81 Qz145a Qz1659.
Definition clear_peer {F}(s:state 64 F)tx (old warm:list table_instance) r:=
List.In r old \/List.In r warm \/exists i,List.In i [8;40] /\gas_cell s tx i=Word(table_address r).
Definition clear_read_cell {F}(s:state 64 F)bs tx msg old fresh warm a:=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/
exists r b len,List.In r((old++fresh)++warm) /\clear_peer s tx old warm r /\instance_segments r b len /\contained_word b len a.

Lemma clear_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm (blk:bool) spec item:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
(blk=false ->List.In(record_offset spec)[8;40]) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Member Safe base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+ left;rewrite ListEq;apply in_elt.
+ right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem clear_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(clear_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto) ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(clear_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false (Build_record_table 8 20 24 32) a G (or_introl eq_refl) ltac:(intros;cbn;tauto) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(clear_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate) ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.


Lemma clear_message_slot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->List.In off [152;160] ->linked_slot s msg off ->
(forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->linked_slot t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & W & Gr & _).
apply(linked_slot_keep s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows /\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd account_index_table message_access_rows)|exists(List.hd account_index_table(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec & In & E).
destruct(row_binding_member s msg _ _ spec W In)as(pre & q & post & Eq & (_ & Sq) & _).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.

Theorem clear_reads_keep {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->beacon_reads s bs tx msg ->
(forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->beacon_reads t bs tx msg.
Proof.
intros Lay P Grow D B (Cache & Idx & Aa & Ak) K.
destruct(clear_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C & I).
split;[exact C|split;[exact I|split]].
- exact(clear_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B (or_introl eq_refl) Aa K).
- exact(clear_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B (or_intror(or_introl eq_refl)) Ak K).
Qed.
Lemma clear_field_apart {F}(s:state 64 F)tx fs spec dst i:
List.Forall2(represents_block_row s tx)tx_rows fs ->List.NoDup(map table_address fs) ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;40] ->
gas_cell s tx(record_offset spec)=Word dst ->List.In i [8;40] ->gas_cell s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows /\ record_offset peer=i).
{ destruct Off as[<-|[<-|[]]];
first [exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer & InP & Eq).
destruct(List.In_nth_error _ _ Member)as(j & J);destruct(List.In_nth_error _ _ InP)as(k & K).
destruct(bound_row_nth _ _ _ j spec Bind J)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ k peer Bind K)as(v & V & (_ & Sv) & _).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as <-;apply Mut;now rewrite Eq.
Qed.
Definition clear_segments {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first old fresh warm b len:=
message_table_regions bs pl rows n bo arr tx log builder fence first b len \/
exists q,List.In q((old++fresh)++warm) /\clear_peer s tx old warm q /\instance_segments q b len.

Lemma clear_target_separation {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm tab:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
gas_cell s tx 24=Word tab ->
exists r,table_address r=tab /\reusable_instance_ready s hp r /\
apart_from(clear_segments s bs pl rows n bo arr tx log builder fence first old fresh warm)r.
Proof.
intros Lay Slot.
set(spec:=Build_record_table 24 52 56 32).
assert(Tin:List.In spec tx_rows)by(right;right;left;reflexivity).
assert(Mut:~List.In(record_offset spec)[8;40])by(cbn;intuition discriminate).
change(gas_cell s tx(record_offset spec)=Word tab)in Slot.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & ND & _).
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as ->.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
exists item;split;[reflexivity|split;[exact(proj1(proj1 Gr item I))|]].
intros b len c k[Own|(q & J & Peer & Seg)] Hit;[exact(proj2(proj1 Gr item I)b len c k Own Hit)|].
refine(proj2 Gr item q I J _ b len c k Seg Hit).
pose proof ND as Nd;rewrite map_app in Nd;apply NoDup_app_remove_r in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
assert(Ne:List.In q(old++pre++post++warm) ->table_address item<>table_address q).
{ assert(L:(old++fresh)++warm=(old++pre)++item::(post++warm))by(rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite L,map_app in ND;cbn[map]in ND.
intros In E;apply(List.NoDup_remove_2 (map table_address (old++pre))(map table_address(post++warm))(table_address item) ND).
rewrite <-map_app,E;apply in_map;rewrite <-app_assoc;exact In. }
destruct Peer as[O|[W|(i & Off & Same)]].
+ apply Ne;apply in_or_app;now left.
+ apply Ne;repeat (apply in_or_app;right);exact W.
+ intros SameAddr;apply(clear_field_apart s tx fresh spec(table_address item)i Tx Nd Tin Mut Slot Off);now rewrite SameAddr.
Qed.

Lemma clear_region {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
clear_read_cell s bs tx msg old fresh warm a ->
exists b len,clear_segments s bs pl rows n bo arr tx log builder fence first old fresh warm b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a.
Proof.
intros Lay D;pose proof Lay as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
destruct D as[B|[T|[M|(q & b & len & J & Peer & Seg & C)]]].
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
exists bs,80;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U B)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
exists tx,72;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U T)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
exists fence,(w2n first-w2n fence);destruct(Bounds _ _ O)as(L & K & U).
refine(conj(or_introl O)(conj L(conj K(conj U _))));unfold contained_word in *;lia.
- pose proof(proj1(proj1 Gr q J))as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exists b,len;split;[right;exists q;auto|exact(conj Lb(conj Ln(conj Eb C)))].
Qed.
End Qz2540.

Module Qz2541.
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
Import Qzd80 Qz1f19 Qz22ae Qz1990 Qz1a6c Qz1a7f Qz1a70 Qz2523 Qz2465 Qz1f2b Qzd77 Qz12c Qzd Qz1b8 Qz96 Qzd6c Qz1210 Qz1e Qze13 Qzf Qz819 Qza01 Qz84f Qz1a0.
Import Qz2540 Qz1f3d Qz24a1 Qz22b0 Qzb Qz1d0 Qz2ef Qz1e76 Qz9a8 Qz1a82 Qz1a9c Qza0 Qz848 Qze66 Qz123c Qza12 Qzf8b Qzd7b Qz89e.
Import Qz2466 Qz253d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\
gas_cell t tx 32=gas_cell s tx 32 /\setter_words s t bs tx msg fence first.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) After Order K Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & Ts & _ & Tx & _).
set(builder:=BuilderKeyBuffer buf).
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L)
by(exists prior;split;[exists rn;exact Facts|exact Pf]).
destruct(storage_mark_preserves head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L
M After Order Gs Rows K Run)as(Gt & next & (count & Post) & Bound).
pose proof(storage_mark_reservations head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L
M After Order Gs Rows K Run)as Res.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx (table_address item) key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(clear_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay (proj2 Slot))
as(r & Addr & Ready & Apart).
rewrite <-Addr in T.
pose proof(reusable_ready_frame s en hp r Entry Ready)as Re.
destruct(setter_layout_globals en fin hp ret Me Hen Al Lim Body)as(Keys & top & P & _ & Grow).
assert(Ptr:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a).
{ intros a A.
destruct(clear_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & Rg & Low & Sz & End & C).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(separated_row_set_word en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(apart_as_segments _ r)Apart b len Rg)C)))). }
pose proof(w2n_lt hp)as Dim.
split;[|split].
2: { unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
2: { refine(setter_words_tx s t bs tx msg fence first hp spec r H Member _ Ready _).
- rewrite Addr;exact(proj2 Slot).
- intros b len Lo Sz Roof Lb Clear a C.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(separated_row_set_word en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists b,len;split;[exact Lo|split;[exact Sz|split;[exact Roof|split;[|exact C]]]].
apply(proj1(apart_as_segments (fun b' len'=>b'=b /\len'=len) r));[|auto].
intros b' len' c k [-> ->];exact(Clear c k). }
refine(conj Gt(conj _(conj _(conj Res(conj _ _))))).
- exists next;split;[exists count,L;exact Post|exact Bound].
- apply setter_full;refine(epilogue_trans s en t (epilogue_frame s en Entry)(epilogue_trans en fin t _ (epilogue_frame fin t Exit))).
split;[exact(reusable_set_high en fin hp r key(n2w 1)ret Re Hen Lim Me T Key V Body)|].
split;[intros k I;apply Keys;cbn[setter_layout_keys map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Body))|].
intros low(h & Ph & Rg);unfold heap_ptr_at in Hen;rewrite Hen in Ph;injection Ph as <-.
exists top;split;[exact P|lia].
- split;[unfold gas_cell;apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia|].
intro Links;exact(proj2(proj2(storage_read_records s t bs pl rows n bo arr tx log builder msg fence first key R
(proj2(proj1(proj2 Gs))) Links (proj2 Order) M K Run))).
- intros Reads;split.
+ exact(clear_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Ptr(proj1 Grow)D B Reads Keep).
+ intros i I;unfold gas_cell;apply Keep;right;right;left;unfold contained_word;destruct I as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2541.

Module Qz2542.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1f23 Qz1f24 Qz1708 Qz1709 Qz174a Qz17d7 Qzd81 Qz1aaf Qz1629 Qz162b Qz1d0 Qz1dd Qzd Qzf Qze32 Qze6a Qza0c Qz819 Qza12 Qz165a Qz1e Qz12c Qzb Qz63c Qz30f Qz1029 Qz1a0 Qzd6c Qz281 Qz1646 Qz164a Qz170b Qz1657.
Import Qz16fb Qz160e Qz2ef Qz96.
Import Qz209 Qzdee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma placed_jdel_updates {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")(table_address r) ->truncate_row s hp r ->
w2n log+journal_bytes<=w2n(table_address r) ->ordered_journal_updates(function_body guestFn_jdel)s log.
Proof.
intros M R H J Cap Before After T Tr Floor;split;intros en At.
- pose proof(proj1(journal_update_origin true false s en(proj1 M)At))as Impossible;discriminate Impossible.
- destruct(journal_update_origin true true s en(proj1 M)At)as(_ & site & y & args & ls & rt & L & Call & Enter & ->).
destruct(jdel_prefix s y bs pl rows n bo arr tx log builder msg fence first (table_address r) hp site args M R H Before After J Cap T L Call)as(_ & Ty & Frame & My).
destruct(targ (Qz1f23.journal_body true)s site y (update_name true) args (proj2 journal_targs) L Call)as(rest & ->).
pose proof(hfam_t_value y (update_name true)(strlit "t")rest _ ls rt ltac:(cbn;tauto)(proj1 My)Enter)as Tc.
exists hp,r;split;[|split;[unfold has_word in *;rewrite Tc;exact Ty|exact Floor]].
apply(truncate_row_data y (set_locals ls(dec_clock y)) hp r eq_refl eq_refl eq_refl).
apply(truncate_row_segments s y hp r Tr (reached_domain _ _ _ _ (lreach_reached _ _ _ _ L))
(Qz63c.reached_byte_order _ _ _ _ (lreach_reached _ _ _ _ L))).
intros b len a Seg W;pose proof(row_segment_bounds s hp r b len Tr Seg)as(_ & _ & End).
pose proof(journal_before_linked_row s hp log r Tr Floor _ _ b len(conj eq_refl eq_refl)Seg)as Gap.
unfold segment_apart in Gap;unfold contained_word in W;apply Frame;lia.
Qed.

Lemma directory_delete_facts {F}(s:state 64 F)addr bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "t")address ->has_word s(strlit "key")addr ->
rollback_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->
jdel_facts3 tx log kbuf address s.
Proof.
intros M Before After High T K(_ & _ & _ & _ & _ & (h & old & past & _ & _ & Id & D0 & _) & _ & Tables & _).
exists addr;split;[exact T|split;[exact K|]].
intros hp r prior D;pose proof D as(_ & Slot & _ & _ & H & _ & J & Cap & (Tr & Floor & _) & _).
pose proof(proj2(proj1(proj2 D0)))as OldWord;rewrite(proj2 Slot)in OldWord;injection OldWord as E.
assert(Ar:table_address r=address)by congruence.
split;[now rewrite Ar|].
eapply(placed_jdel_updates s bs pl rows n bo arr tx log builder msg fence first hp r);try eassumption.
now rewrite Ar.
Qed.
End Qz2542.

Module Qz2543.
Import lemmas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qz257 Qzb Qz2542 Qzd7d Qzd71 Qz1745 Qz1742 Qz17d6 Qz17d7 Qz17cc Qz1733 Qz170b Qz1795 Qz1935 Qzd79 Qzd6c Qz17c1 Qz1639 Qz1650 Qze2a Qz1e Qz2ef Qzd78 Qz1d0 Qzf0f Qze00 Qz1607 Qz11b7 Qze03 Qzdff Qzf Qz819 Qza12 Qz1629 Qz1a0 Qze6a Qze32 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem clear_history {F} root(start s t:state 64 F) addr ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached root start(function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")address ->has_word s(strlit "key")addr ->P s ->
w2n tx+72<=w2n address -> P t.
Proof.
intros P Ms Tx Low Before After At Run T K Live High.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(directory_delete_facts s addr bs pl rows n bo arr tx floor log kbuf address builder msg fence first
M Before After High T K
(floored_live_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live))as(_ & _ & _ & Ext).
destruct Live as(prior & (rn & L & N & Cap & D & Tg & R & O & E & Cv) & Floor).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & Slot & _ & _ & H0 & _ & Jl & Jc & Sd & _).
pose proof(heap_fold s hp h0 H H0)as ->.
destruct(Ext hp outer rws Dir)as(TxO & Ord).
pose proof Sd as(TrO & LogO & _).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
set(G:=L++items)in *.
assert(Io:List.In outer items)by exact(tx_slot_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO)).
assert(IoG:List.In outer G)by(apply in_or_app;right;exact Io).
assert(Fit1:w2n rn+1<dimword 64)by(change journal_capacity with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Tout:has_word s(strlit "t")(table_address outer))by(rewrite Id;exact T).
assert(TgO:journal_targets s log(w2n rn)(known_journal_table s tx(table_address outer)rws)).
{ rewrite Id;apply(jt_registry s tx log address prior rws);[intros p0 Rp;apply Reg;exact Rp|exact Tg]. }
destruct(journal_delete_rollback_directory s t bs pl rows n bo arr tx log builder msg fence first hp outer rws kbuf addr ret rn
R Before After TxO M Tout K Dir N Cap TgO Ptr Keys Inner Low Ord Run)
as(top & c & Ht & Le & Nt & Capt & _ & Dir' & Tgt & Ptrt & Keyst & Innert).
set(Region:=fun b len=>(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q G /\table_address q<>table_address outer /\instance_segments q b len).
assert(Ol:owns log journal_bytes)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,instance_segments q c0 k ->88<=w2n c0 /\24<=k /\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->contained_word b len x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+journal_bytes)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_ & _ & B3);unfold contained_word in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_ & _ & B3).
pose proof(proj2(proj1 Gr q I)log journal_bytes b len Ol Sg)as Sp.
unfold contained_word,segment_apart in *;split;lia. }
assert(OutO:forall b len x,Region b len ->contained_word b len x ->~instance_cell outer x).
{ intros b len x Rg Cx(b' & n' & Sg & C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sq)]]].
- pose proof(proj2(proj1 Gr outer IoG)bs 80 b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)tx 72 b' n' Otx Sg)as Sp;unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2 Gr outer q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold contained_word,segment_apart in *;lia. }
destruct(tx_dir_rows s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16 & f24 & f32 & f48 & f64 & I16 & I24 & I32 & I48 & I64 & S16 & S24 & S32 & S48 & S64 & NDa).
assert(Eo32:table_address outer=table_address f32)by(pose proof(proj2 Slot)as Sl;rewrite S32 in Sl;injection Sl as E0;exact(eq_sym E0)).
set(Q:=fun u:state 64 F=>owner_hist u tx log /\(forall b len x,Region b len ->contained_word b len x ->memory u x=memory s x) /\
exists stop,heap_ptr_at u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\truncate_row u stop outer).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox & Kx & stop & Px & Ax & Sx & Trx);split;[exact(hist_eqs x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold heap_ptr_at;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(truncate_row_data x y stop outer Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)TrO)))]]).
destruct(jdel_hist_actual_gen2 Q root start s t bs pl rows n bo arr tx log builder msg fence first hp rn address addr ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)
as(Ot & Kt & stop & Pt & At' & Span & Trt).
{ intros en u v Ncap OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:truncate_row en top0 outer).
{ apply(truncate_row_raise_bound en hp top0 outer);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp outer TrO DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp outer b len TrO Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(journal_before_linked_row s hp log outer TrO LogO log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Tn':has_word en(strlit "t")(table_address outer))by(rewrite Id;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+journal_bytes<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=journal_capacity).
{ rewrite<-(n2w_w2n rn)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;change journal_capacity with 524288 in Ncap;lia]. }
assert(TxCell:forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off).
{ intros off Lo;unfold gas_cell.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Wa:w2n(tx+n2w off)%w=w2n tx+off)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(Own:forall off r0,List.In off[16;48;64] ->gas_cell en tx off=Word(table_address r0) ->truncate_row en top0 r0 ->apart_from(instance_segments r0)outer).
{ intros off r0 Iof Gc Tr0.
assert(Ex:exists f,List.In f fresh /\gas_cell s tx off=Word(table_address f) /\table_address f<>table_address outer).
{ rewrite Eo32;cbn[List.In]in Iof;destruct Iof as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];
(split;[assumption|split;[assumption|]]);intro E0;rewrite E0 in NDa;
inversion NDa as[|x1 l1 N1 NDb];subst;inversion NDb as[|x2 l2 N2 NDc];subst;inversion NDc as[|x3 l3 N3 NDd];subst;
inversion NDd as[|x4 l4 N4 NDe];subst;cbn in *;tauto. }
destruct Ex as(f & If & Sf & Nf).
assert(IfG:List.In f G)by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;exact If).
destruct(O hp rn H N off Iof)as(r & Sr & Trw & Apl & _).
assert(Erf:r=f).
{ rewrite Sf in Sr;injection Sr as E0;exact(reusable_address_unique s hp hp r f(proj1 Trw)(proj1(proj1 Gr f IfG))(eq_sym E0)). }
subst r.
assert(Trf:truncate_row en top0 f).
{ apply(truncate_row_raise_bound en hp top0 f);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp f Trw DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp f b len Trw Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(Apl log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
rewrite TxCell in Gc by(cbn in Iof;destruct Iof as[<-|[<-|[<-|[]]]];lia).
rewrite Sf in Gc;injection Gc as Ea.
rewrite(reusable_address_unique en top0 top0 r0 f(proj1 Tr0)(proj1 Trf)(eq_sym Ea)).
exact(proj2 Gr outer f IoG IfG(fun E0=>Nf(eq_sym E0))). }
assert(ApTx:apart_from(fun b n0=>b=tx /\n0=72)outer)by(intros b n0 c0 k[-> ->]Sg;exact(proj2(proj1 Gr outer IoG)tx 72 c0 k Otx Sg)).
split;[|split].
- exact(nonowner_hist_fwd en u tx log(rn+n2w 1)%w top0 outer addr v true OHen H0e A0e(proj2 S0e)Cen Men(proj1 Tre)Tn' Kn
(fun Hf=>ltac:(discriminate Hf))Tx TxTop Low LogTop Cc
ApTx
(journal_before_linked_row s hp log outer TrO LogO)Own Run2 Cu).
- pose proof(runtime_delete_writes en u outer top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x Rg Cx;rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1 & B2);exact(OldEn x B1 B2).
- destruct(linked_member_delete en u top0 outer v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct & Lt).
exists top0;split;[unfold heap_ptr_at in *;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq & Wq & Wide & _);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
pose proof Dir' as(Ts' & _ & _ & Atp & Htp & Ltp & _).
pose proof(heap_fold t stop top Pt Htp)as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qz257.run_keeps_key _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ts,Ts';reflexivity).
destruct(rt_member_replace3 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L outer outer top Lay Gr Ne Io Pt At' Span Gbs Gts Dom Byt Kt
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt & Et).
exists prior;split;[|exact Floor];exists c,L;refine(conj Nt(conj Capt(conj _(conj _(conj Rt(conj Ot(conj Et Cv))))))).
- exists top,outer,rws;split;[exact Reg|split;[lia|split;[exact Id|split;[exact Dir'|split;[exact Ptrt|split;[exact Keyst|exact Innert]]]]]].
- rewrite<-Id;apply(jt_registry t tx log(table_address outer)rws prior);[intros p0 Rp;apply Reg;exact Rp|exact Tgt].
Qed.
End Qz2543.

Module Qz2544.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz21ff Qz2543 Qz2524 Qz2309 Qz2167 Qz1990 Qz1a6c Qz1a7f Qz1a80 Qz1a70 Qz1a82 Qz2523 Qz2465 Qz1a73 Qz1a6d Qzd77 Qz12c Qzd Qz1c13 Qz258 Qzb Qz170b Qz96 Qzd6c Qz1e Qz2ef Qz1d0 Qza0 Qzf0f Qz18d2 Qz18b8 Qze00 Qz1e97 Qz1607 Qz11b7 Qze03 Qzf Qz819 Qza12 Qz15 Qz1629 Qz848 Qz1a0 Qz89e Qze6a Qze32.
Import Qz2466 Qz253d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_delete {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 32=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached Qz15.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\
gas_cell t tx 32=gas_cell s tx 32 /\setter_words s t bs tx msg fence first.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as
(prior & (rn & L & N & C & D & Tg & R & O & E & Cv) & Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0 & outer & rws & _ & _ & Id & (_ & Sl & _ & _ & H0 & _ & J & Cap & (Tr & LogO & _) & _) & _).
pose proof(heap_fold s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(returning_jdel_writer_frame Qz15.entry_call start s t hp log (table_address outer) key rn ret M H Lim FitLog J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
{ split;[exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Arr ltac:(lia) s t M Gs Ls Same Dom Byte)|].
split;[|intros owns Rt b len Own0 Lb a Cell0;now rewrite(f_equal fst Same:memory t=memory s)].
exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Same)). }
assert(Lt:Live t).
{ rewrite Id in T.
exact(clear_history Qz15.entry_call start s t key ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)
Ms ltac:(lia) ltac:(lia) Before After At Run T K Ls Bound). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _
M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Se:gas_cell en tx 32=Word(table_address outer)).
{ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Rs:truncate_row en next outer).
{ apply(truncate_row_raise_bound en hp next outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(row_segments_below s hp outer b len Tr Seg).
pose proof(journal_before_linked_row s hp log outer Tr LogO log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Target:exists h q,heap_ptr_at en h /\table_address q=table_address outer /\truncate_row en h q)
by(exists next,outer;auto).
pose proof(beacon_tx_delete head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec _ rv Me Gen Member
ltac:(cbn;intuition discriminate) Se Target Te Ev)as Gfin.
assert(Pres:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(combine_runtime_regions s bs tx msg fence first extra base Rt R)as Both.
apply(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I)).
refine(reserved_tables_across_journal s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After (or_intror Own) _ _ De Be (fun a Bound0=>Jf a(or_introl Bound0))).
all:rewrite Ge,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Pres base R)as Pen.
pose proof(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L (table_address outer)
Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
assert(r=outer)by(exact(reusable_address_unique s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(runtime_delete_writes en fin outer next rv (proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a).
{ intros a A.
destruct(replay_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & Rg & Lb & Sz & End & Ca).
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(Apart b len c k Rg Hit);unfold contained_word,segment_apart in *;lia.
- apply Jf;[left;unfold contained_word in Ca;lia|].
destruct A as[B|[X|[Y|(u & c & k & J0 & Peer & Seg & Cont)]]];try(unfold contained_word in *;lia).
pose proof(proj2(proj1 Gr u J0)log journal_bytes c k Own Seg).
unfold contained_word,segment_apart in *;lia. }
assert(P:heap_ptr_at t next).
{ change(heap_ptr_at(state_frame t)next);rewrite Ft;change(heap_ptr_at fin next).
unfold heap_ptr_at;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
pose proof(w2n_lt hp)as Dim.
split;[|split].
2: { unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
2: { apply(setter_words_tx s t bs tx msg fence first hp spec outer H Member Slot (proj1 Tr)).
intros b len LoSaved SzSaved RoofSaved LbSaved ClearSaved a CSaved.
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & HitSaved & AwSaved);pose proof(ClearSaved c k HitSaved);unfold contained_word,segment_apart in *;lia.
- apply Jf;unfold contained_word in CSaved;[left;lia|lia]. }
refine(conj (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)
(conj Lt(conj _(conj _(conj _ _))))).
- apply setter_full;split.
+ intros a Hi;change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c & len & Seg & C0);pose proof(row_segments_below en next outer c len Rs Seg);unfold contained_word in C0;lia.
+ split.
* intros k I;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);rewrite Ft.
transitivity(FLOOKUP(globals en)k).
-- exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Me) Ev).
-- rewrite Ge,!FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
* split;[exact Dom|].
intros low(h & Ph & Rg);unfold heap_ptr_at in H;rewrite H in Ph;injection Ph as <-.
exists next;split;[exact P|lia].
- exact(preserve_reservations_trans s fin t bs tx msg fence first (preserve_reservations_trans s en fin bs tx msg fence first Pres Del)
(preserve_reservations_frame fin t bs tx msg fence first Ft)).
- refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
exact(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen (Del base Pen)
Member ltac:(intros sp [->| ->];cbn;lia) Se Me Te (or_intror Ev)).
- intros Reads;split.
+ exact(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp next old fresh warm Lay P(proj1 Span)Dom Byte Reads Keep).
+ intros i I;unfold gas_cell;apply Keep;right;right;left;unfold contained_word;destruct I as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2544.

Module Qz2545.
Import Qz9f8 Qz8a6.
Import Qz45e Qz1a61.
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
Import Qz12c Qz1990 Qz2519 Qz1a6c Qz251a Qz2523 Qz2465 Qzd Qzb Qz45e Qz136 Qz1eda Qzd6c Qz428 Qz1e Qze13 Qz7ca Qz1d0 Qz1e3 Qzf Qz15 Qz1847.
Import Qz2524 Qz2535 Qz21ff Qz1a70.
Import Qz2536 Qz2539.
Import Qz253a Qz253f Qz2541 Qz2544.
Import Qz2466.
Import Qz22cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_complete input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(setter_clear input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros x y v Site M Gx Lx _ Run.
refine(clear_effects input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D M (reached_trans _ _ _ _ _ _ Sys Site) Gx Lx PL Before After ltac:(lia) Array ltac:(lia) Order Run _ _).
- intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
- intros a b r tab q Hit _ Ga La Sl T K Ev.
exact(clear_delete start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
Map Ga La PL Before After Output Array Floor Sl T K Hit Ev).
Qed.
End Qz2545.

Module Qz2546.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e0c Qzd Qz45e Qz428 Qz1e Qz2ef Qz1d0 Qz754 Qzf Qz15 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Import SourceSemantics.
Lemma setter_sponge {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start(function_body guestFn_set_code)s ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros Ms Base Path Run.
pose proof(path_mapped _ _ _ _ Ms Path)as M.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;
pose proof(proj2(authorization_runtime_layout start c q Ms Base eq_refl
(reached_child _ _ _ _ _ _ At(seq_left_run q rest c))))as Sc end.
unfold keccak_scratch_layout in Sc;unfold c in Sc;cbn [set_var set_locals globals]in Sc.
rewrite G in Sc;cbn[set_locals dec_clock globals]in Sc;rewrite !FLOOKUP_UPDATE in Sc;exact Sc.
Qed.
End Qz2546.

Module Qz2547.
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
Import Qz21ff Qz2482 Qz251e Qz1990 Qz1a6c Qz2148 Qz2480 Qz1a70 Qz1a82 Qz2521 Qzd77 Qz12c Qzd Qzb Qz33d Qz1937 Qz96 Qz136 Qzd9f Qzd6c Qz1e Qz1d0 Qza1 Qzf20 Qzf Qz1a0 Qzdfe Qz9b.
Import Qz2522.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem deposit_heap_entry (s en mid:state 64 F) child message:
mapped en ->active_child en child ->frame_record child ->G en ->Live en ->
returned_deposit s en mid child message ->
exists x y rv hp len key,
reached finish_body s (function_body guestFn_set_code)x /\
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) /\mapped x /\G x /\Live x /\active_child x child /\
heap_ptr_at x (heap_next hp (len+n2w 8)%w) /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")len /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\w2n len<=65536 /\w2n hp+w2n len<=w2n heap_limit /\
preserves_reservations en x bs tx msg fence first /\call_records en x tx msg /\replay_extension en x bs tx msg /\
recovery_safe en x child /\gas_cell x child 160=panSem.Word(n2w 0) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
memory_globals mid=memory_globals y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp & os & fs & ws & H & Al & Cap & _).
destruct(returned_setter s en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(setter_heap head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step (eq_trans Gl (f_equal (fun g=>g |+ (strlit "heap_ptr",ValWord(heap_next hp (len+n2w 8)%w))) (proj1 Fee))))as(Gx & Lx).
destruct(install_resources en x bs pl rows n bo arr tx log builder msg fence first _ _ Step
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P & C & R).
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Step|]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Back)))))))))))))))))).
Qed.
End Install.
End Qz2547.

Module Qz2548.
Import Qz9f8 Qz8a6.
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
Import Qz12c Qz1990 Qz2519 Qz1a6c Qz251a Qz2523 Qz2465 Qzd Qzb Qz45e Qz136 Qz1eda Qzd6c Qz428 Qz1e Qze13 Qz7ca Qz1d0 Qz1e3 Qzf Qz15 Qz1847.
Import Qz2524 Qz2535 Qz21ff.
Import Qz2536 Qz2539.
Import Qz253a Qz253f Qz2541 Qz2544.
Import Qz96 Qz2545 Qz2546 Qz2522 Qz2482 Qz251e Qz21e3 Qz2480 Qz247e Qz1a82 Qz33d Qzd9f Qzf0e Qza1 Qz2ef.
Import Qz2547 Qz432 Qzdfe Qz1a0 Qz9b.
Import Qz2466.
Import Qz2483 Qz2448 Qz1a70 Qz22cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem deposit_complete input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->setter_child en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->
returned_deposit s en mid child message ->
setter_words en mid bs tx msg fence first /\memaddrs mid=memaddrs en /\(forall low,allocated_through low(globals en) ->allocated_through low(globals mid)) /\
G mid /\Live mid /\setter_child mid child rec bs tx msg /\gas_cell mid child 160=panSem.Word(n2w 0) /\
preserves_reservations en mid bs tx msg fence first /\call_records en mid tx msg /\replay_extension en mid bs tx msg /\
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory en a) /\
(forall name,List.In name [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals en)name).
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Sp Low Ret.
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(deposit_heap_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Back & Dom & Byte).
assert(Sep:readable_key bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:gas_cell x message 32=gas_cell en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold gas_cell;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(created_key_keep en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(setter_sponge start x y rv Map Base (reached_trans _ _ _ _ _ _ Sys Hit) Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:setter_child x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(recovery_stack en x child child Safe Fr(or_introl eq_refl) Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl) Buf).
- split;[exact(recovery_links en x child child Safe Fr(or_introl eq_refl) msg Cells Links)|exact Rx]. }
pose proof(setter_complete input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
sponge_state_address sponge_pad_address sponge_frontier rv D Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body)as(Effect & Wxy).
pose proof Effect as(Gy & Ly & _).
pose proof(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia)
y mid (mapped_preserved _ _ _ _ Body Mx) Gy Ly Back Dom Byte)as End.
destruct(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y mid Effect End)
as(Gm & Lm & Prot & Pr & Ca & Rep).
pose proof(setter_child_frame x mid child rec bs tx msg Fr Prot Rep Cx)as Cm.
destruct(Prot sp ltac:(rewrite(proj2 Safe)by(cbn;tauto);exact Sp))as(W & K & Dt & Grow).
split.
{ refine(setter_words_trans en x mid bs tx msg fence first Res _ _).
- apply(setter_words_heap en x bs tx msg fence first hp (table_heap_before _ _ _ _ Heap)).
intros a _;exact(table_older_words _ _ _ _ Heap a).
- intros owns Rt b size Own L a C;rewrite(f_equal fst Back:memory mid=memory y).
exact(Wxy owns Rt b size Own L a C). }
destruct Heap as[H0 H1 Al Span _ _ Dx _ _].
split;[exact(eq_trans Dt Dx)|split].
{ intros low(h & Ph & Rg);apply Grow.
unfold heap_ptr_at in H0;rewrite H0 in Ph;injection Ph as <-.
exists(heap_next hp (len+n2w 8)%w);split;[exact H1|lia]. }
refine(conj Gm(conj Lm(conj Cm(conj _(conj (preserve_reservations_trans en x mid bs tx msg fence first Res Pr)
(conj(call_records_trans en x mid tx msg Calls Ca)(conj(replay_trans en x mid bs tx msg R Rep)(conj _ _)))))))).
- unfold gas_cell;rewrite W;[exact Zero| |];destruct Fr as(_ & Roof & _);assert(B:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia.
- intros a B Out;rewrite(W a ltac:(lia) ltac:(lia));exact(proj1 Safe a ltac:(lia) Out).
- intros name I;rewrite(K name I);exact(proj2 Safe name I).
Qed.
End Qz2548.

Module Qz2549.
Import Qz9f8 Qz8a6.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz122f Qz21ff Qz2484 Qz2548 Qz247e Qz1990 Qz21e3 Qz1a6c Qz2479 Qz202f Qz2483 Qz1a82 Qz2478 Qz2476 Qz231f Qz251a Qz2465 Qzd77 Qz12c Qzd Qzb Qz33d Qz18f Qz45e Qz96 Qzd9f Qzd6c Qz1e Qz497 Qze13 Qz2ef Qz7ca Qz1d0 Qza0 Qz769 Qz1e3 Qzf Qz15 Qz1847.
Import Qz432.
Import Qz2466.
Import Qz2448 Qz1a70 Qz22cc.
Import Qz477 Qz2482.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_switch input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
exists mid u last,(exists sn,reached finish_body s creation_finish_prefix sn /\state_frame sn=state_frame s /\
has_word sn(strlit "kind")(n2w 2) /\has_word sn(strlit "child")child /\has_word sn(strlit "msg")message /\
evaluate(creation_finish_prefix,sn)=(None,mid) /\returned_deposit s sn mid child message) /\
setter_words s mid bs tx msg fence first /\
memaddrs mid=memaddrs s /\(forall low,allocated_through low(globals s) ->allocated_through low(globals mid)) /\
G mid /\Live mid /\setter_child mid child rec bs tx msg /\gas_cell mid child 160=panSem.Word(n2w 0) /\
mapped mid /\call_records s mid tx msg /\replay_extension s mid bs tx msg /\
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) /\
(forall name,List.In name [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\has_word u(strlit "kind")(n2w 2) /\has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
(en & mid & Site & Frame & Kind & Ch & Ms & Pre & Le & Ge & Ret & Next).
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal (@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(joint_to_reads s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first J)as Reads.
assert(Child:setter_child s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(setter_child_frame s en child rec bs tx msg Fc (setter_full s en(epilogue_frame s en Frame))
(replay_frame s en bs tx msg Frame) Child)as Ce.
assert(Loce:readable_target bs tx msg fence first en child)by exact(readable_target_frame bs tx msg fence first s en child Frame Loc).
destruct(deposit_complete input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret)
as(Kept & Dm & Grow & Gm & Lm & Cm & Zero & Pres & Records & Replay & High & Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(High a H(recovery_away child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold gas_cell;apply Hi;rewrite frame_slot_offset by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
exists mid,u,last.
split. { exists en;do 6(split;[assumption|]);exact Ret. }
split.
{ refine(setter_words_trans s en mid bs tx msg fence first (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal (@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj (mapped_preserved _ _ _ _ Pre Me)
(conj (call_records_trans s en mid tx msg (call_records_frame s en tx msg Frame) Records)
(conj (replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay)
(conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal (@memory _ _) U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite frame_slot_offset by lia;lia.
- refine(preserve_reservations_trans s en u _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _).
refine(preserve_reservations_trans en mid u _ _ _ _ _ Pres _).
exact(preserve_reservations_trans _ _ _ _ _ _ _ _ (proj1(switch_keeps_reservations mid parent prev bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ U)).
- intros i I;unfold gas_cell;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(replay_frame s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold gas_cell;rewrite Mu0;apply Hi;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2549.

Module Qz254a.
Import Qz9f8 Qz8a6.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz122f Qz21ff Qz2516 Qz2486 Qz2517 Qz2484 Qz2482 Qz1990 Qz2518 Qz2549 Qz21e3 Qz1a6c Qz2479 Qz202f Qz2483 Qz1f6b Qz2322 Qz2478 Qz2487 Qz250e Qz250d Qz231f Qz13fc Qzd77 Qz12c Qzd Qz33d Qz45e Qz96 Qzd9f Qz120e Qzd6c Qz1e Qz121e Qz497 Qze13 Qz1b17 Qz7ca Qz1d0 Qza0 Qz432 Qz13fd Qz1b21 Qzf20 Qzf Qz819 Qze74 Qz15 Qz1847.
Import Qz2466.
Import Qz2448 Qz1a70 Qz22cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
finish_kept s bs tx msg fence first parent prev z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(normal_switch input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & _ & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Zero. }
refine(finish_kept_frame s bs tx msg fence first parent prev last z (eq_sym End) _).
refine(proj1(saved_normal_creation s bs tx msg fence first parent prev Low Gap Limit u last child ew result
Um Ku Cu Eu Fu Fr (proj1 Initial) _ Flow Dispatch)).
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev (or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).
destruct(normal_arm_kept head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok)as((Exit & Calls & Watch) & Room).
pose proof(proj1(low_return_records tx msg mid x (tables_room bs pl rows n bo arr tx log builder msg fence first mid Tables)
Dom Byte ltac:(apply Names;right;now left) ltac:(intros;now rewrite MemX)))as Kx.
refine(conj (conj (saved_exit_trans s x y _ _ _ _ _ _ _ Ix0 Exit)
(conj (call_records_trans s mid y tx msg Records(call_records_trans mid x y tx msg Kx Calls)) _)) Room).
intros a W;rewrite(Watch a W),MemX;apply Hi;
destruct Fr as(L & Roof & _);destruct W as[->|H];try rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
End Qz254a.

Module Qz254b.
Import Qz9f8 Qz8a6.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz21ff Qz2486 Qz2484 Qz1990 Qz254a Qz21e3 Qz1a6c Qz2479 Qz1a82 Qz2487 Qz231f Qz1f71 Qz12c Qzd Qz33d Qz45e Qz96 Qzd9f Qzd6c Qz1e Qze13 Qz7ca Qz1d0 Qzf Qz15 Qz1847 Qz9b.
Import Qz2448 Qz1a70 Qz22cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_at_selection input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
finish_kept s bs tx msg fence first parent prev z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold active_child in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->gas_cell s child i=gas_cell before child i).
{ intros i Small;unfold gas_cell;apply High.
destruct Fr as(Lo & Hi & _);change(w2n heap_limit)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(LocS:readable_target bs tx msg fence first s child).
{ refine(readable_target_regions bs tx msg fence first before s child _ _ (WordKeep 112 ltac:(lia)) Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia. }
refine(normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qz254b.

Module Qz254c.
Import Qz9f8 Qz8a6.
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
Import Qz21ff Qz2510 Qz2484 Qz1a6c Qz2479 Qz2478 Qz250f Qz2511 Qz2476 Qz2487 Qz250e Qz250d Qz2514 Qz2485 Qz231f Qz1f6a Qz1f5e Qz13fc Qzd77 Qz12c Qz47c Qz33d Qz280 Qz206 Qz1b20 Qzd9f Qzfc5 Qz120e Qz1e Qz121e Qz206e Qz497 Qz1b0f Qz1d0 Qza0 Qz13fd Qz1ba7 Qzf Qze74 Qz11ad.
Import Qz2486 Qz2326 Qz206a.
Import Qz232e Qzd Qz2ef Qz254b Qz2233 Qz1f71 Qz45e Qz18e Qz36a Qzd6c Qze13 Qz7ca Qz1e3 Qz15 Qz1847.
Import Qz2448 Qz1a70 Qz22cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem saved_finish_creation input ctxt s0 fuel lower sys head (before after:S)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start main sys ->
reached main sys frame_iteration before ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->(forall ev,active_child before ev ->readable_target bs tx msg fence first before ev) ->
saved_finish_gap bs pl rows n bo arr tx log buf address msg fence first head cell dir floor packet stop before after ->
creation_mismatch before.
Proof.
intros Decl start main Map Base Sys Path Unp Pairs Time PL Before After Output Array Height Sponge Nibble OriginHead Order
Banked Located (x & ep & s & t & result & child & rec & parent & previous & kind & message & rest &
Site & X & Epi & Same & Visit & Run & Flow & Head & Links & Back & Bank & M & Pl & Bo &
Hit & Protection & Calls & Pass & (Gs & Transition) & Ready & Lost).
pose proof Head as(C & L & _ & _ & _ & _ & Ahead & _ & _ & A & R & EnLink).
destruct(classic(kind=n2w 2))as[->|Kind].
{ specialize(Transition eq_refl).
exists child,rec,parent,previous,message,rest;split;[exact C|split;[exact L|]].
intro Matched;apply Lost.
refine(normal_at_selection input ctxt s0 fuel lower sys head before s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent previous message result rest
Decl Map Base Sys (reached_trans _ _ _ _ _ _ Path Hit) Unp Pairs Time PL Before After Output Array Height Sponge Nibble OriginHead Order
Banked Protection Calls Pass (Located child (proj1 C)) Matched Ready Head _ Bank Pl Bo Flow).
apply NNPP;intro Fail;apply Lost.
exact(failed_creation_saved before s t head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent previous message result rest M Bank Ready Head Flow Transition Fail). }
exfalso;apply Lost.
assert(Regular:beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s).
{ destruct Ready as(J & e & r & p & pr & k & m & St & Lk & Other).
pose proof St as(_ & Cur & _);rewrite R in Cur;injection Cur as <-.
pose proof(proj1(proj2(proj2 Lk)))as Tag;rewrite(proj1(proj2(proj2 EnLink)))in Tag;injection Tag as <-.
split;[exact J|exists e,rec,p,pr,kind,m;exact(conj St(conj Lk(conj Kind Other)))]. }
destruct(message_entry_records head s t result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Gs Pl Bo Regular Flow Run)as(Step & HighWords).
enough(SavedEnd:saved_exit s t parent previous bs tx msg fence first).
{ exact(conj SavedEnd(conj Step(HighWords parent (proj1 SavedEnd)))). }
set(builder:=BuilderKeyBuffer buf)in *.
set(G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
destruct Ready as(Joint & e & r & p0 & prev & k & m & Stack & Link &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog).
pose proof Stack as(Ev0 & Cur0 & _);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & P16 & P40).
pose proof EnLink as(L0 & L8 & L16 & L40).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
rewrite L16 in P16;injection P16 as <-;rewrite L40 in P40;injection P40 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) EnLink Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(BankU:return_bank u parent previous).
{ apply(return_bank_frame s u parent previous);[intros;unfold gas_cell;now rewrite Mem|exact Bank]. }
assert(Initial:saved_exit s u parent previous bs tx msg fence first).
{ refine(conj Ev(conj Cur(conj _(conj _(conj _ _))))).
- intros a H;now rewrite Mem.
- exact(preserve_reservations_trans s (switch_parent s parent previous) u _ _ _ _ _
(proj1(switch_keeps_reservations s parent previous bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ Frame)).
- intros;unfold gas_cell;now rewrite Mem.
- intros;unfold gas_cell;now rewrite Mem. }
refine(saved_exit_frame s last t _ _ _ _ _ _ _ (eq_sym End) _).
refine(saved_message_dispatch s bs tx msg fence first parent previous Low Gap Limit finish_body s u last kind result Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia) _ Flow Dispatch).
intros p v o Which LocalSite Arm Ok;split.
2:{ intro Eq;subst o;exact(saved_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
refine(saved_exit_trans s u v _ _ _ _ _ _ _ Initial _).
destruct Which as[->| ->].
- exact(failed_arm_saved s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu BankU Zero View Arm Ok).
- exact(returned_arm_saved head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu BankU Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Ok).
Qed.
End Qz254c.

Module Qz254d.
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
Import Qzd80 Qz21ff Qz1990 Qz2204 Qzd77 Qz12c Qz47d Qzb Qz174c Qz1937 Qzd6c Qz5cd Qzdec Qz281 Qz1e Qza0 Qz1634 Qzf.
Open Scope N_scope.
Local Opaque guest_table evaluate.



Section RestoreRecords.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first address:word 64)(lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first lo.

Theorem beacon_epilogue_records(x ep:state 64 F):
mapped x ->Live x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(Qz47d.epilogue_call,x)=(None,ep) ->call_records x ep tx msg.
Proof.
intros M Lx Before After Low Ord Run.
destruct(epilogue_exit x ep (proj1 M)Run)as[Fr|(e & last & sw & Fe & Snap & ArgSnap & W & Stop & Fl)].
- exact(call_records_frame x ep tx msg Fr).
- refine(call_records_trans x last ep tx msg _ (call_records_frame last ep tx msg Fl)).
assert(Me:mapped e)by(change(mapped(state_frame e));rewrite Fe;exact M).
destruct(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo x e Fe Lx)
as(prior & (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) & Floor).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last /\call_records x last tx msg)by exact(proj2 Post).
clear Stop Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[exact(conj Me(call_records_frame x e tx msg Fe))|].
destruct IH as(Mw & Records).
pose proof(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia) Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & Outer & (_ & OuterSlot & _ & _ & _ & _ & Jl & _) & _) & Targets & _).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(mapped_preserved _ _ _ _ B Mw)|].
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
refine(call_records_trans x w u tx msg Records _).
refine(call_records_trans w fin u tx msg _ (call_records_frame fin u tx msg FrU)).
refine(beacon_replay_records w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men _ T K _).
+ assert(Mem:memory en=memory w)by exact(f_equal (@memory _ _) FrEn).
destruct Known as[(off & I & _ & Sl)|[Eq|Rg]].
* left;exists off;split;[cbn in I|-*;tauto|unfold gas_cell;rewrite Mem;exact Sl].
* left;exists 32;split;[cbn;auto|unfold gas_cell;rewrite Mem,Eq,<-Outer;exact(proj2 OuterSlot)].
* now right.
+ destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval].
Qed.
End RestoreRecords.
End Qz254d.

Module Qz254e.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qz2328 Qz21fd Qz21fe Qz21e3 Qz2233 Qz1f5e Qz12c Qz206 Qz207 Qzd9f Qzf58 Qz70 Qz2df Qzd81.
Import Qz232e.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_loss (head:S) msg bs tx fence first (Filter:S->S->Prop) cut (C G:S->Prop):Prop:=
exists x y,Qzf58.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
located_target (dec_clock x) msg bs /\remaining_links (dec_clock x) tx /\
saved_callers bs tx msg fence first (dec_clock x) /\creation_links (dec_clock x) /\
~creation_links (dec_clock y) /\Filter (dec_clock x) y.

(* Pick the first failure of any property, so each writer can use all four
   preconditions even if one property is restored before the paid CALL. *)
Lemma first_paid_loss (head:S) msg bs tx (FT FM FS FC:S->S->Prop) cut (C G:S->Prop) pl rows n bo arr log builder fence first:
creation_links (dec_clock(initial_frames head)) ->
saved_callers bs tx msg fence first (dec_clock(initial_frames head)) ->
located_target head msg bs ->remaining_links head tx ->
(forall x,Qzf58.driver_prefix head x ->cut<=clock x ->C x /\G x) ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first) ->
(forall x y,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->located_target (dec_clock x) msg bs ->
remaining_links (dec_clock x) tx ->saved_callers bs tx msg fence first (dec_clock x) ->creation_links (dec_clock x) ->~located_target y msg bs ->FT (dec_clock x) y) ->
(forall x y,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->located_target (dec_clock x) msg bs ->
remaining_links (dec_clock x) tx ->saved_callers bs tx msg fence first (dec_clock x) ->creation_links (dec_clock x) ->~remaining_links y tx ->mark_damage (dec_clock x) y tx ->FM (dec_clock x) y) ->
(forall x y,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->
located_target (dec_clock x) msg bs ->remaining_links (dec_clock x) tx ->saved_callers bs tx msg fence first (dec_clock x) ->creation_links (dec_clock x) ->~saved_callers bs tx msg fence first (dec_clock y) ->
FS (dec_clock x) y) ->
(forall x y,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->
located_target (dec_clock x) msg bs ->remaining_links (dec_clock x) tx ->saved_callers bs tx msg fence first (dec_clock x) ->
creation_links (dec_clock x) ->~creation_links (dec_clock y) ->FC (dec_clock x) y) ->
forall u,Qzf58.driver_prefix head u ->enters_loop frame_guard u=true ->cut<=clock u ->
~(located_target u msg bs /\remaining_links u tx /\saved_callers bs tx msg fence first (dec_clock u) /\creation_links (dec_clock u)) ->
creation_loss head msg bs tx fence first FC cut C G \/
saved_loss bs tx msg fence first head FS cut C G \/
target_loss head msg bs FT cut C G \/mark_loss head tx FM cut C G.
Proof.
intros Init Base Seed Links States Tables CheckT CheckM CheckS CheckC u Prefix;induction Prefix as[|x y Trace IH On Run];intros Next Bound Missing.
- exfalso;apply Missing;split;[exact Seed|split;[exact(mark_links_data head (initial_frames head) tx eq_refl eq_refl eq_refl Links)|exact(conj Base Init)]].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(frame_loop_enter x On)as(w & _ & _ & Pos).
destruct(classic(located_target x msg bs /\remaining_links x tx /\saved_callers bs tx msg fence first (dec_clock x) /\creation_links (dec_clock x)))as[(Loc & Good & Saved & Matched)|No];[|exact(IH On ltac:(lia) No)].
pose proof(Qzf58.prefix_next head x y Trace On Run)as To.
destruct(States x Trace ltac:(lia))as(Cx & Gx);destruct(States y To Bound)as(Cy & Gy).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(mark_links_data x (dec_clock x) tx eq_refl eq_refl eq_refl)in Good.
assert(Less:clock y<clock x)by lia.
destruct(classic(creation_links (dec_clock y)))as[Linked|BadLink].
2:{ left;exists x,y;refine(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less
(conj Cx(conj Gx(conj Cy(conj Gy(conj Loc(conj Good(conj Saved(conj Matched(conj BadLink _))))))))))))))).
exact(CheckC x y Trace On ltac:(lia) Run Next Bound Loc Good Saved Matched BadLink). }
right;destruct(classic(saved_callers bs tx msg fence first (dec_clock y)))as[Sy|BadSaved].
2:{ left;destruct(saved_failure bs tx msg fence first y BadSaved)as(rec & p & Edge & Lost).
pose proof(CheckS x y Trace On ltac:(lia) Run Next Bound Loc Good Saved Matched BadSaved)as Filter.
exists x,y,rec,p;exact(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less
(conj Cx(conj Gx(conj Cy(conj Gy(conj Loc(conj Good(conj Saved(conj Filter(conj Edge Lost))))))))))))))). }
right;destruct(classic(located_target y msg bs))as[Here|Lost].
+ right;assert(Bad:~remaining_links y tx)by(intro K;exact(Missing(conj Here(conj K(conj Sy Linked))))).
exists x,y;refine(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less
(conj Cx(conj Gx(conj Cy(conj Gy(conj Good(conj Bad _)))))))))))).
pose proof(locate_mark_damage (dec_clock x)y tx Good
(missing_mark y _ _ _ _ _ _ _ _ _ _ _ _ (Tables y To Next Bound) Bad) Dom Byte)as Damage.
exact(conj Damage(CheckM x y Trace On ltac:(lia) Run Next Bound Loc Good Saved Matched Bad Damage)).
+ left.
assert(Fail:exists ev,active_child y ev /\~target_location y ev msg bs).
{ apply NNPP;intro None;apply Lost;intros ev Active;apply NNPP;intro Bad;apply None;exists ev;auto. }
destruct Fail as(ev & Active & Bad).
exists x,y,ev;refine(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less
(conj Cx(conj Gx(conj Cy(conj Gy(conj Loc(conj Active(conj Bad _))))))))))))).
split;[exact(CheckT x y Trace On ltac:(lia) Run Next Bound Loc Good Saved Matched Lost)|].
destruct(classic(active_child x ev))as[A|N];[right|now left].
destruct(classic(gas_cell y ev 112=gas_cell x ev 112))as[Same|N];[right|now left].
destruct(Loc ev A)as(pm & addr & Slot & Field & Key & Place).
exists pm;split;[exact Slot|intro Eq;apply Bad].
exists pm,addr;exact(conj(eq_trans Same Slot)(conj(eq_trans Eq Field)(conj Key Place))).
Qed.
End Qz254e.

Module Qz254f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e1 Qz2259 Qz21dd Qz21df Qz1cd1 Qz1f0e Qz1f0d Qz2263 Qz1f0f Qz1d89 Qzd77 Qzd Qz257 Qz2e8 Qz361 Qz200 Qzd9f Qzd6c Qz1c07 Qz1e Qzfa Qz1ac2 Qza0 Qza1 Qz13fd Qzf Qzee5 Qz1a0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Lemma caught_packet_tail {F}(s pre y z u:state 64 F) ev bs pl rows n bo arr tx log buf address msg fence first lo exn:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped pre ->state_frame z=state_frame pre ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame y=state_frame u ->
packet_tail_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo y.
Proof.
intros Before After M Z Err Call Y rec addr Fr Gap Clear Away Hand (Reg & Stack & Apart & Az).
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z;exact M).
destruct(caught_handler_body z u exn(proj1 Mz)Err Call)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
assert(E:state_frame entry=state_frame pre)by exact Z.
assert(Fin:state_frame y=state_frame last)by exact(eq_trans Y End).
pose proof(cellP_data pre entry ev rec addr (memory s addr)(f_equal (@memory_globals _) E)
(conj Stack(conj Apart Az)))as(Sx & _ & Ax).
pose proof Sx as((Ev & Cur & Empty & Pl) & Bank & _).
assert(Lo:scratchStart<=w2n rec).
{ destruct Pl as(b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & _ & Low & Ord & _).
destruct Bank as(b1 & c1 & t1 & _ & _ & T1 & Tr & _);rewrite T in T1;injection T1 as <-;lia. }
destruct(exception_frame_keys entry last ev rec err v [strlit "ev"] ltac:(vm_compute;reflexivity) Mz Empty Ev Cur Fr Gap Arg Body)as(GEv & Keep).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
split;[|split;[|split;[|split]]].
- refine(regions_frame s last y _ _ _ _ _ Fin _).
refine(regions_compose s entry last _ _ _ _ _ (regions_frame s pre entry _ _ _ _ _ E Reg) _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame entry last _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
- rewrite(f_equal(@memory 64 _)Fin:memory y=memory last),(Keep addr Hand);exact Ax.
- unfold active_child;rewrite(f_equal(@globals 64 _)Fin:globals y=globals last),GEv by(cbn;auto);exact Ev.
- intros L Rows.
apply(rows_frame_step last y bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L Before After Fin).
apply(rows_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L Before After entry last exception_fn _
(rows_frame_step pre entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rows) Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a Bound;apply Words;lia.
- intros ws item kb Cache.
refine(cache_frame_eq last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fin _).
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ Dom Be _
(cache_frame_eq pre entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cache)).
+ intros key I;apply Keys;apply in_or_app;now left.
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Body).
+ intros q Bound;apply Words;lia.
Qed.

Lemma after_refund_packet {F}(s pre t y:state 64 F) ev bs pl rows n bo arr tx log buf address msg fence first lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rejection_tail pre t ev ->
packet_tail_ok s t ev bs pl rows n bo arr tx log buf address msg fence first lo y ->
packet_tail_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo y.
Proof.
intros Before After Tail Post rec a Fr Gap Cls Away Hand Q.
destruct(Tail s bs tx msg fence first rec a Fr Gap Cls Away Q)as(W & Path).
destruct(Post rec a Fr Gap Cls Away Hand W)as(Reg & Eq & Ev & Rows & Cache).
refine(conj Reg(conj Eq(conj Ev(conj _ _)))).
- intros L Input;exact(Rows L(refund_rows pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Input)).
- intros ws item kb Input;exact(Cache ws item kb(refund_cache pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Input)).
Qed.
End Qz254f.

Module Qz2550.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz2256 Qz2257 Qz2263 Qz21e1 Qz2259 Qz225a Qz225b Qz226a Qz21e2 Qz1f5d Qzd77 Qz1cbe Qzd Qz157f Qz362 Qz1b30 Qz96 Qz136 Qz2da Qz24e Qzfc5 Qzd6c Qz1c07 Qz487 Qz1f40 Qzf33 Qzf57 Qz1e Qz13b8 Qz959 Qz1b17 Qz2ef Qz30f Qz1d0 Qza0 Qza1 Qzf Qz15 Qzaf.
Import Qz226d Qz490 Qzfa6 Qz2090 Qzf85.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition funds_failure (h:S) f0 ev:Prop:=
exists u a site f args x p ls rt val z,
frame_record ev /\w2n u+104<=w2n ev /\
copy_clear ev u a /\handler_outside ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive") /\calls_here site f args /\
reached(before_mark funds_mark(function_body f0))h site x /\Ctx ev u a x /\
Qz1d0.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\~Ctx ev u a z.

Lemma funds_loss start h pre f0 r ev root stack rec tail l kb:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
reached Qz15.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
~quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
funds_failure h f0 ev.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M N X (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live) Init Bad.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,setup_plain x z ev ->Links ev x ->Links ev z).
{ intros x z (Heap & Slots & _) (DataX & aa & ak & Linked).
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,frame_record ev ->w2n u+104<=w2n ev ->copy_clear ev u a ->
handler_outside ev u a ->cellP s ev u a(memory s a) ->LiveAt ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
enough(Ctx ev u a pre)as((Wa & Da & _) & _)by exact(conj Wa Da).
refine(funds_prefix_watch s bs tx msg fence first ev u a Fr Gap Cls Hand (Links ev) Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as(J & Bf & Ga);split.
- destruct(setup_expand start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
exact(conj Wa(conj Da Links)).
- exact(proj2(light_extend start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
apply NNPP;intro Lost;apply None0.
assert(Cold:f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev).
{ intros -> Key;apply Lost.
exact(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev u a args p ls rt v (path_mapped _ _ _ _ Mh Visit) Fr Gap Cls Before After I0 Enter Body Good Key). }
assert(Site:f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists op,(op=241 \/op=242) /\opcode_decl op=f0).
{ destruct Kind as[->| ->];[exists 241;split;[now left|reflexivity]|exists 242;split;[now right|reflexivity]]. }
destruct Handler as(op & Op & Fn);rewrite <-Fn in Visit.
refine(funds_other_warm op h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name op)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(funds_masked_argument op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena (proj1 X) Init) site x args p ls rt Visit Here Mk Enter). }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
exists u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split;[intros u a Fr Gap Cls Hand Cell;exact(proj1(Every u a Fr Gap Cls Hand Cell))|].
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:owned_packet_cell s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(reject_watch_seed s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls & _ & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_ & Hand & _).
exact(proj2(Every rec _ Fr Gap Cls Hand Cell)).
Qed.
End Loss.
End Qz2550.

Module Qz2551.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23e3 Qz23e5 Qz2260 Qz21d1 Qz21d8 Qz1cbe Qzd Qz200 Qz24e Qzd9f Qz1e Qzfa Qz7ca Qz7d9 Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qz982 Qzaf.
Import Qz21db Qz21da Qz1d1 Qz1f60 Qz21d9.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.

Definition funds_transfer (f:decl 64) (h t:S) (r:option(result 64)) ev:Prop:=
exists pre en mid value u target,r=Some(panSem.Return value) /\
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) /\
caller_path funds_mark target u(function_body f)h /\memory_globals pre=memory_globals u /\paid_addresses u en /\
memory_globals en=memory_globals pre /\active_child en ev /\
reached(function_body f)h begin_generic en /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
state_frame t=state_frame mid /\guest_arenas en /\transfer_gap en /\~funds_input h pre ev.

Lemma funds_path_transfer input ctxt s0 k lower d u f h t r ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->active_child h ev ->
reached frame_dispatch_call d(function_body f)h ->
((exists v,r=Some(panSem.Return v) /\packet_loss_shape t) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
funds_path f h t r ev (fun _=>False) ->funds_transfer f h t r ev.
Proof.
intros D start U P Site Run Time Kind M Ev Local Exit Path.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Exit as[(v & E & _)|E];[left;now exists v|now right]. }
assert(Ga:forall en,reached(function_body f)h begin_generic en ->guest_arenas en).
{ intros en Reach.
pose proof(reached_trans _ _ _ _ _ _ Local Reach)as At.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Site At) _).
pose proof(reached_exit_clock _ _ _ _ At)as Le;rewrite Run in Le;exact(N.le_trans _ _ _ Time Le). }
destruct(funds_success f h t r ev Kind M Flow Ga Path)
as(pre & m & Exec & (target & Path0) & Data & (en & mid & value & -> & Reach & A & En & Gen & End & Addr) & Geo).
destruct Exit as[(v & _ & Bad)|(ex & E)];[|discriminate E].
destruct(Geo en Reach En)as(rec & Fr & Gap & Ar).
exists pre,en,mid,value,m,target;refine(conj eq_refl(conj Exec(conj Path0(conj Data(conj Addr _)))));refine(conj (eq_trans En(eq_sym Data))(conj A(conj Reach(conj Gen(conj End(conj (Ga en Reach) _)))))).
enough(transfer_gap en)as Loss.
{ split;[exact Loss|].
destruct Loss as(en' & msg & _ & _ & _ & NoRows).
intro Rows;apply NoRows;exact(handler_launch_rows _ _ _ _ _ _ Exec Reach Data (eq_trans En(eq_sym Data)) Addr
(funds_input_rows h pre m ev f target Kind M Fr Ev Path0 Rows)). }
apply(busy_missing_tables input ctxt s0 k lower d u en D U P Site Run Time (reached_trans _ _ _ _ _ _ Local Reach)).
apply NNPP;intro No.
refine(push_no_loss_without_transfer input ctxt s0 k en mid ev rec [] D
(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Local Reach))
A (Ga en Reach) Ar (conj Fr(conj Gap _)) (or_intror No) Gen (packet_loss_data t mid(f_equal (@memory_globals _) End) Bad)).
intros a I;inversion I.
Qed.
End Qz2551.

Module Qz2552.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2551 Qz21db Qz2263 Qz1f5d Qz1f5e Qzd77 Qz1cbe Qzd Qz24e Qz11a8 Qzfa Qzf Qz118b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Section Paid.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition paid_ready (h pre:S) ev:Prop:=
lookup_indexes pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
transaction_fields_after_record pre tx /\remaining_links pre tx /\current_key h pre ev bs.

Lemma paid_missing start kb f (h pre t:S) r ev:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
funds_transfer f h t r ev ->~paid_ready h pre ev.
Proof.
intros(ws & item & L & _ & _ & _ & _ & _ & _ & Rows) Exec (_ & Carry & _)
(x & en & mid & value & u & target & _ & Ex & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Miss)
(Ix & Order & Links & Key).
rewrite Exec in Ex;injection Ex as <-.
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo L
(Carry L Rows) Ix Order Links)as(Tables & J).
apply Miss;exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first;auto.
Qed.
End Paid.
End Qz2552.

Module Qz2553.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22cc Qz2440 Qz21d9 Qz2456 Qz2448 Qz223d Qz12c Qzd Qz125c Qz12dc Qz200 Qzd9f Qz118c Qz95b Qzfa Qz7ca Qz375 Qz1ee4 Qz1dd Qz1d0 Qz1e3 Qzf Qz15 Qz982.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.


Theorem readable_busy_impossible input ctxt s0 k lower d u s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
reached frame_dispatch_call d begin_generic s ->transfer_gap s ->readable_launch_rows s ->False.
Proof.
intros D start U P Site Run Time R
(en & msg & Context0 & _) Rows.
pose proof Context0 as(entry & child & cr & a & final & out & Path & Ret & Local & Frame & Act & Cur & Fr & Lo & Gap & Full & At & Busy & Own & High & Order & Miss & (hp & Heap) & Jr & site & Here & Cm & Args & Cells).
pose proof(reached_trans _ _ _ _ _ _ R (reached_trans _ _ _ _ _ _ Path Local))as Nested.
pose proof(reached_trans _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
apply Miss.
assert(Ev:active_child en child)by(unfold active_child;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:gas_cell en child 112=Word msg)by(unfold gas_cell;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
destruct Rows as(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
(Tables & Ix & Fld & Links) & Log & From & To & A & B).
pose proof(indexed_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ix Fld Links Heap)as Live.
assert(Lift:forall key,readable_key bs tx anchor fence first s key ->readable_key bs tx anchor fence first en key).
{ intros key [K|K];[now left|right].
refine(created_key_keep s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(relocation_heap s en bs tx anchor fence first hp hp Heap X Y)). }
destruct(Args sender recipient From To)as(Send & Recv).
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(creation_transfer_switch input ctxt s0 k lower en res fin child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Pro Whole Cut Ev Fr Ptr Live (eq_trans Jr Log)
(eq_trans(Cells 16 ltac:(lia))Send) (eq_trans(Cells 32 ltac:(lia))Recv)
(Lift sender A) (Lift recipient B) p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_ & _ & Keep).
refine(Keep a High _).
intros w y rv Hit Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ (path_code _ _ C0 _ _ Pro) _ _ Seen)as Cx.
assert(E:body=function_body guestFn_move_ether)by(rewrite(Qz125c.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(reached_trans _ _ _ _ _ _ Move Hit)as Read.
exact(returning_prologue_witness_separate input ctxt s0 k en w y rv a lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Whole Exit)) Pro Read High Order Exit).
Qed.
End Qz2553.

Module Qz2554.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2551 Qz2553 Qz244d Qz2456 Qz2263 Qz1f5d Qz1f5e Qzd77 Qz1cbe Qzd Qz200 Qz136 Qz24e Qzd9f Qz11a8 Qz1e Qz7ca Qz1d0 Qz1e3 Qzf Qz15 Qz118b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Section Paid.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition readable_paid_ready (h pre:S) ev:Prop:=
lookup_indexes pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
transaction_fields_after_record pre tx /\remaining_links pre tx /\readable_current_key h pre ev bs tx msg fence first.

Lemma readable_paid_missing input ctxt s0 k lower d out kb f (h pre t:S) r ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,out) ->lower<=clock out ->
reached frame_dispatch_call d(function_body f)h ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->frame_record ev ->active_child h ev ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
funds_transfer f h t r ev ->~readable_paid_ready h pre ev.
Proof.
intros D start U P Site Call Time Local K Mh Fr Eh (ws & item & L & _ & _ & _ & _ & _ & _ & Rows) Exec (_ & Carry & _)
(x & en & mid & value & u & target & _ & Ex & Path & Data & Addr & En & _ & Reach & _ & _ & _ & Gap & _)
(Ix & Order & Links & Key).
rewrite Exec in Ex;injection Ex as <-.
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo L
(Carry L Rows) Ix Order Links)as(Tables & J).
refine(readable_busy_impossible input ctxt s0 k lower d out en D U P Site Call Time (reached_trans _ _ _ _ _ _ Local Reach) Gap _).
refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Data En Addr _).
exact(readable_input_rows h pre u ev f target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first K Mh Fr Eh Path Tables J Key).
Qed.
End Paid.
End Qz2554.

Module Qz2555.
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
Import Qz1cd0 Qz2e9 Qz2c1 Qz1cd5 Qz1f0e Qz1cdf Qz2361 Qz2351 Qzd Qzb Qz2529 Qz45f Qz45e Qz1210 Qz1e Qz95b Qz1d5 Qz2ef Qz7ca Qzb1 Qz1d0 Qz130e Qza0 Qzc41 Qza27 Qz205c Qz1e3 Qzf Qz819 Qzafe Qz15 Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Lemma cache_prefix_heap_only {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at x hp ->heap_ptr_at y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
+ exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame x y hp stop ws item Ready (proj1 Bounds) (Keys (strlit "ws") ltac:(discriminate)) D B _).
intros base len a R W;apply Keep.
pose proof(cache_regions_fit x hp ws item Low Ready base len R);unfold contained_word in W;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds (Keys (strlit "bs") ltac:(discriminate)) (Keys (strlit "ts") ltac:(discriminate)) D B _).
intros a Cell;apply Keep;exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem resident_getter_cache input ctxt s0 k lower sys s t ws item kb bs pl rows n bo arr tx log builder msg fence first key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G s ->witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables Work Sponge Phase Block Addr Run Time.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E;exact(cache_frame_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(resident_paid_cache input ctxt s0 k sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys (Qz1e3.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key Tx Bs (Ad _ Addr) GE). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_ & _ & _ & hp & os & fs & warm & (H & A & Hi & BT & TF & FM & MF & FH & _) & _).
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
exact(cache_prefix_heap_only b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Tb H Pt Al Span
(empty_globals b u (path_mapped _ _ _ _ Map Site) Empty) Dom By Keep).
Qed.
End Qz2555.

Module Qz2556.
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
Import Qz1cd0 Qz2e9 Qz2c1 Qz2361 Qz2359 Qz1d89 Qzd Qzb Qz2529 Qz45f Qz45e Qz1a9c Qzd6c Qz1e Qz95b Qz1d5 Qz2ef Qz7ca Qzb1 Qz1d0 Qza0 Qzc41 Qza27 Qz205c Qz1e3 Qzf Qzafe Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem resident_getter_rows input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E;exact(rows_frame_step a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(resident_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qz1e3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) GE). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
exact(rows_heap_step b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After).
Qed.
End Qz2556.

Module Qz2557.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qz1cd0 Qz1ceb Qz1ce9 Qz21dd Qz21df Qz1f0c Qz1f0e Qz1f0d Qz1cdf Qz22cc Qz21a1 Qz2276 Qz249a Qz2448 Qz2555 Qz2556 Qz2467 Qz249b Qz1d89 Qz12c Qzd Qz1cc8 Qz45e Qz1a9c Qz96 Qz26 Qz120e Qzd6c Qz11a8 Qz483 Qz1cb5 Qzf33 Qzf38 Qz1e Qz19c8 Qze13 Qz13b8 Qz11e9 Qz2ef Qz7ca Qz1d0 Qza14 Qz130e Qz1e3 Qzf Qz1d85 Qz15 Qz13fe Qz118b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_self_rows input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz15.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
readable_key bs tx msg fence first h target ->transaction_fields_after_record h tx ->
witness_cache_after_workspaces start ws ->
let P:=fun s=>cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\
preserves_regions h s bs tx msg fence first /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(_ & _ & _ & J0 & Ix0 & _).
refine(selfbalance_fee_body body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & _ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Cc & Rows & Rec & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(regions_frame h x y _ _ _ _ _ F Rec)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx (Cc & Rows & Rec & J & Ix & a & b & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
split;[exact(rows_stack_step stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(regions_stack stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))))).
- intros en z v Site (mid & Fee & Eq) Key (Cc & Rows & Rec & J & Ix & a & b & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
destruct TK as[Sep|TK].
{ assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Key Cc)|].
split;[exact(get_account_rows input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) Floor Before After target Kp Kb Key Rows)|].
destruct(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L) Floor target Kp Kb Key)as(Reg & High).
split;[exact(regions_compose h en z _ _ _ _ _ Rec Reg)|].
split;[exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get)as(I & Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame h en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory en=memory mid).
apply(proj2(proj2(stack_phrase_catalog_footprint balance_fee h mid ev rec 2%nat None eq_refl
(path_mapped _ _ _ _ M Root) Fr (proj1(proj1(proj1 J0))) Fee Logic.I))).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(created_key_regions h en bs tx msg fence first target Rec TK)as KeyE.
destruct(created_key_reads en bs tx msg fence first target KeyE (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_setter_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia) Get)
as(Iz & Linked & _ & Protected & Pass & Marks & Words).
pose proof(protected_chain en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split;[exact(resident_getter_cache input ctxt s0 k lower sys en z ws item kb bs pl rows n bo arr tx log builder msg fence first target v
D M Sys Visit U V Cc Work Floor Kp Kb Key Get ltac:(lia))|].
split;[exact(resident_getter_rows input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v
D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(regions_compose h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qz2557.

Module Qz2558.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d87 Qz21dd Qz21df Qz1f0e Qz21bc Qz1cdf Qz2557 Qz2448 Qz1f0f Qz1d89 Qz12c Qzd Qz45e Qz1a9c Qz200 Qz26 Qzd6c Qz483 Qz1cb5 Qzf33 Qz1e Qze13 Qz13b8 Qz11e9 Qz2ef Qz7ca Qzf0e Qz1d0 Qz130e Qza0 Qz1e3 Qzf Qz15 Qz118b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_self_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
readable_key bs tx msg fence first s target ->transaction_fields_after_record s tx ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
witness_cache_after_workspaces start ws ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Work Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys (function_body guestFn_op_selfbalance)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_selfbalance,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
assert(RegH:preserves_regions s h bs tx msg fence first).
{ refine(regions_frame s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros;unfold gas_cell;now rewrite Mem. }
pose proof(cache_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Cache.
assert(Id:preserves_regions h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(readable_self_rows input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb
D Sys Site U V Time Floor Order Before After N Lim Ch Th (readable_key_regions bs tx msg fence first s h target RegH TK) FieldsH Work
(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh))))))) Run Good)as(Cy & By & _ & Jy & _).
exact(conj(proj1(proj1(proj1 Jy)))(conj Cy By)). }
split.
- refine(simple_cache main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first (or_introl eq_refl) At Fetch Ms Fr Lo Gap _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & C0 & _);exact(conj A C0).
- refine(simple_rows_dispatch main sys s t root stack ev rec tail 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items (or_introl eq_refl) At Fetch Ms N Lo Before After _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & _ & B);exact(conj B A).
Qed.
End Qz2558.

Module Qz2559.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21dd Qz1cdf Qz21ff Qz21e0 Qz1f6f Qz2262 Qz21cc Qz21ce Qz2331 Qz20a4 Qz2257 Qz244b Qz2558 Qz2471 Qz2499 Qz2308 Qz249d Qz1f5d Qzd77 Qz1c10 Qzd Qz362 Qz1418 Qz1b30 Qz45e Qz1a9c Qz2031 Qz1f6e Qz200 Qz96 Qz1b20 Qzd9f Qz1bc3 Qzd6c Qz1c07 Qz1cb5 Qzf33 Qz13b8 Qz11e9 Qz1b17 Qz7ca Qz1d0 Qz1ba7 Qz1e3 Qzf20 Qzf Qz15 Qz118b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_log_self input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb root stack ev rec tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record s tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
scratchStart<=w2n rec ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s -> log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
N X C Lo Ix L Fetch Call Saved ((Res & Pack) & NoOverlap & Capacity).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1 X))as(Ev & Cur & _).
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(saved_copy_clear ev rec a \/copy_clear ev rec a) ->handler_outside ev rec a ->
cellP s ev rec a(memory s a) ->
call_records s t tx msg /\bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+ refine(proj2(proj1(selfbalance_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _ (or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+ exact(saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(reserved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(Cls0 & Hand0 & Unt0 & Rx0 & Cell0).
assert(Clear0:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _ (or_intror Clear0) Hand0 Cell0)as(_ & (((Et & _) & _) & _) & _).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
preserves_regions s t bs tx msg fence first /\memory t x=memory s x).
{ intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(W x (or_intror(conj Cls(conj Unt(conj Rx Skip)))) Hand Cell))). }
pose proof(packet_headers_preserved s t ev rec Fr Full (fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:preserves_regions s t bs tx msg fence first).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj1(Keep (ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
assert(Both:forall items,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items).
{ intros items Rows;exact(readable_self_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo items ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix Rows Fetch Call). }
pose proof(proj1(Both L0 LiveRows))as Ct.
split;[split|split].
4:{ exact(capacity_headers s t ev rec Ev Id Capacity Fr Full (fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev Ev q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev Ev q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev Ev))as(items & Rows & Apart).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact(proj2(Both items Rows)).
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z (Stable b len Alloc) Seg).
- intros e Ae (w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Ct) Cache)as(Ew & Eq);subst w q.
apply(NoOverlap ev Ev);exists ws,item,b,len,c,z;exact(conj (proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qz2559.

Module Qz255a.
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
Import list.
Import pan_commonProps.
Import Qz1cd5 Qz21cc Qz21cb Qz2117 Qz1f6b Qz1f55 Qz1f6e Qz1ba7 Qzf20 Qza12 Qz1a0.
Open Scope N_scope.
Import ListNotations.

Lemma allocated_packet_ranges {F}(s:state 64 F)bs tx msg fence first ev rec tail hp:
heap_ptr_at s hp ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
forall b len,packet_allocations s ev b len ->
w2n msg+176<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros Ptr (owns & R & Del) Log b len P.
assert(Bounds:forall X,runtime_tables_owning s bs tx msg fence first X ->X b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros X (h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) I.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact(Fit b len I). }
destruct P as[D|(l & c & Slot & Data & Size & Small & Low & ->)].
- destruct(Del ev rec (or_introl eq_refl) b len D)as(I & Above).
exact(conj Above(Bounds owns R I)).
- destruct(Log l b c Slot Data Size Small Low)as(Above & X & T & I).
exact(conj Above(Bounds X T I)).
Qed.

Lemma cache_carry_packet {F}(s t:state 64 F)bs pl tx msg fence first ev rec tail hp ws item next:
heap_ptr_at s hp ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
live_cache s ws item ->cache_locations pl bs msg item ->~parked_cache_overlap s ev msg ->
cache_carry hp item next ->live_cache t ws next ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
~parked_cache_overlap t ev msg.
Proof.
intros H Chain Log Old Loc Clear Carry New Back.
pose proof(allocated_packet_ranges s bs tx msg fence first ev rec tail hp H Chain Log)as Bounds.
pose proof Chain as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
assert(Away:apart_from(packet_allocations s ev)item).
{ intros b len c k P Seg.
pose proof(proj1(Bounds b len P))as Low.
destruct(Loc c k Seg)as[(_ & End)|High];[right;lia|].
apply NNPP;intro Bad;apply Clear;exists ws,item,b,len,c,k;auto 8. }
pose proof(Carry _ Away(fun b len P=>proj2(Bounds b len P)))as Kept.
intros(w & q & b & len & c & k & Other & Alloc & Seg & _ & _ & Bad).
destruct(live_cache_unique t ws next w q New Other)as(_ & ->).
exact(Bad(Kept b len c k (Back b len Alloc) Seg)).
Qed.
End Qz255a.

Module Qz255b.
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
Import list.
Import pan_commonProps.
Import Qz1f37 Qz1f0e Qz1cdf Qz1f19 Qz1f5c Qz1f18 Qz2118 Qz1a6c Qz2117 Qz2120 Qz24aa Qz24b0 Qz24ab Qz1a82 Qz1f55 Qz1d89 Qz1f3b Qz1f3e Qz1f2b Qz1f3d Qz1cdd Qz1f48 Qz1cdb Qzd77 Qzd Qz170a Qzb Qz197 Qz1b8 Qz170d Qz1727 Qz45e Qz1a9c Qz169f Qzd6c Qzeba Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz7d9 Qz1d0 Qz130e Qza0 Qz1e3 Qzf Qz1029 Qz15 Qza01 Qz84f Qz1726 Qz1a0 Qz1847 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem readable_storage_placed_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n pl+64<=w2n ws ->88<=w2n pl ->cache_placed c ws bs ->mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
cache_placed mid ws bs /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R PW Base Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
pose proof(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc))as Rz.
pose proof(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rz)as Rx.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- apply(cache_placed_slab c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a La U;rewrite(storage_mark_slab head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx (bind_same _ _ _) Mark a ltac:(lia) U).
change(memory z1 a=memory c1 a);apply U1;left;lia.
- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(readable_block_frame z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
split.
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx (bind_same _ _ _) Mark).
Qed.

Theorem readable_get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->
cache_placed c ws bs ->cache_locations pl bs msg item ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
forall base:word 64,(forall x,reached read_storage_body c after_storage_mark x ->
exists h,heap_ptr_at x h /\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(readable_storage_placed_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
PW ltac:(lia) Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & Lmid & EndRun & Close & Pm & A & Km & Cm & Gm & Rm).
pose proof(lreach_reached _ _ _ _ Lmid)as Mid.
destruct(storage_read_split read_storage_body c mid last addr v Mid (proj1(path_mapped _ _ _ _ M Mid)) A EndRun)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- pose proof(eq_trans Close Frame)as E.
split;[exact(cache_placed_eq mid t ws bs E Pm)|].
exists item;exact(conj(cache_frame_eq mid t ws item kb bs pl rows n bo arr tx log builder msg fence first E Cm)(conj Sep(conj Loc (fun _ _ _ A _=>A)))).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory mid ptr).
{ intros ptr L H;rewrite (f_equal (@memory 64 _) Next:memory before=memory marked), (Slab ptr L H).
rewrite (f_equal (@memory 64 _) Entry:memory mark=memory mid);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
pose proof(cache_placed_slab mid before ws bs item kb pl rows n bo arr tx log builder msg fence first Cm Pm
(fun a L H=>Keep a ltac:(lia) H))as Pb.
destruct(storage_cache_placed_post input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nib) (NibOrder nib Nib) Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd & next & Cn & Sn & Locations & Carry).
pose proof(eq_trans Close Exit)as E.
split;[exact(cache_placed_eq done_ t ws bs E Pd)|].
exists next;refine(conj(cache_frame_eq done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first E Cn)(conj Sn(conj Locations _))).
intros base BoundAt X Apart Bounds.
destruct(BoundAt before AtWitness)as(h & Ptr & LowH).
apply(Carry h Ptr X Apart).
intros b len I;specialize(Bounds b len I);lia.
Qed.
End Qz255b.

Module Qz255c.
Import Qzeba Qz1ab9 Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qzef2 Qzeec Qz505 Qz1cd1 Qz1f09 Qz1f0e Qz1f0d Qz1cdf Qz1f19 Qz1f5c Qz22ad Qz1d9b Qz1d97 Qz1d8a Qz2118 Qz1f2d Qz1a6c Qz1a5f Qz2117 Qz24aa Qz255b Qz24af Qz24b2 Qz1a82 Qz1f0f Qz1f2e Qz1f31 Qz1f06 Qz1f55 Qz1db4 Qz1f3a Qz2122 Qz1d89 Qz1f3b Qz1db0 Qz1f50 Qz1f05 Qz1dbb Qz1dbc Qz1dba Qz10bb Qzd77 Qz12c Qzd Qz257 Qz258 Qzb Qz1622 Qz13eb Qz1710 Qz1717 Qz1715 Qz45e Qz1a9c Qz200 Qz136 Qz1bc3 Qzd6c Qz1624 Qz483 Qzf33 Qz1e Qz95b Qze13 Qz1bf6 Qz959 Qz2ef Qz7ca Qz95a Qzf0e Qz1dd Qz9ab Qz30f Qz1d0 Qza14 Qz130e Qza1 Qz1967 Qz1e3 Qz1623 Qzf Qz1029 Qze74 Qz15 Qz13fe Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Import Qz1418.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem readable_sload_placed_read input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep PW Placed Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(T:has_word x(strlit "target")target).
{ destruct Slot as[Safe|(Top & Away)].
- exact(sload_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(sload_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(sload_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pc.
destruct(readable_get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep K88 ltac:(lia) PW Pc Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(PlacedOut & nextOut & CacheOut & GapOut & LocOut & Carry).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase;apply(Carry base).
intros u Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sload_witness_floor h u base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem readable_sload_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\R t /\bank_words h t ev rec /\
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib PW Ph Loc Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun (y:state 64 HostMemory) row=>cache_prefix y ws row kb bs pl rows n bo arr tx log builder msg fence first).
set(LiveCache:=fun y=>cache_placed y ws bs /\exists row,C y row /\
storage_cache_gap bs pl bo tx log msg fence items row /\cache_locations pl bs msg row /\
(forall base,heap_ptr_at h base ->cache_carry base cache row)).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte ((Px & row & Cx & Sx) & Gx & Rx).
split.
{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;now rewrite(f_equal fst Eq:memory y=memory x).
- exists row;split;[|exact Sx].
apply(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption.
+ intros;now rewrite(f_equal snd Eq:globals y=globals x).
+ now rewrite(f_equal snd Eq:globals y=globals x).
+ intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1(proj2 Post))(conj(proj2(proj2 Post))(conj Bank(proj1 Post)))). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj (conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ A _=>A)))))) (conj Gh Rh)) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit (LiveX & Gx & Rx) En Body Flow.
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
split.
{ destruct LiveX as(Px & row & Cx & Sx).
split.
- apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply LowW;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x z _ _ Dom Byte LowW Cx).
+ intros k' I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx (arithmetic_reader_sound 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Dom Byte (conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split.
exact(readable_sload_placed_read input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep PW Ph Loc Gh Rh Visit Here En Body ltac:(lia)).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
exact(proj2(readable_sload_get_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Here En Body ltac:(lia))).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(readable_sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply W;lia || assumption.
Qed.

Theorem readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->(installed_key_before start pl \/w2n kb+128<=w2n pl) ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->readable_block s bs target ->
witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G t /\startup_stack t ev rec /\
floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz9ab.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
(* Delay the frame application until the complete dispatch supplies ws. *)
set(Post:=cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun x:state 64 HostMemory.HostMemory=> G x /\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post)).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W (Gx & H);split.
{ destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & (Gt & Qt) & St);exact(conj Gt(conj St(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))))). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sload)h)in Body.
change(evaluate(function_body guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(readable_sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After O BA LowFloor (fun q u L=>Sk q u(lreach_reached _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _ (lreach_reached _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(cache_prefix_reads _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq x (set_locals ls(dec_clock x)) ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P Cache)as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec(proj1 Live))(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec(proj1 Live)) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(initialized_read_frames input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
destruct(readable_sload_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead PW (cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh Gap Stack Frames Eval Good End)
as(Gy & Ry & Bank & Py & next & Cy & Sn & Locations & Carry).
split;[exact Ry|split;[split;[exact Gy|]|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End Qz255c.

Module Qz255d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz21dd Qz255a Qz1f6f Qz2262 Qz21ce Qz1d97 Qz20a4 Qz2257 Qz1a6c Qz24aa Qz244b Qz255c Qz24b2 Qz1f74 Qz20e8 Qz22d8 Qz22d9 Qz1f3b Qz1f5d Qzd77 Qzd Qz1622 Qz1b30 Qz45e Qz1935 Qz2031 Qz1f6e Qzda6 Qz200 Qzd9f Qzd6c Qz1ae7 Qz1e Qz13b8 Qz1b17 Qz7ca Qz1d0 Qz1ba7 Qzf20 Qzf Qz15 Qza01 Qz1847.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_sload_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target ((Res & Pack) & Clear & Capacity) Layout.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(readable_sload_dispatch_reservations input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call)as KeptRegions.
assert(Transfer:preserves_regions s t bs tx msg fence first).
{ intros X0 R0;exists X0;split;[exact(KeptRegions X0 R0)|auto]. }
destruct(readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(_ & _ & RowsT & Pt & next & Ct & GapT & LocT & Carry).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)
as((((Et & _) & _) & _) & _).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & SmallC & High & Eq)].
- destruct C as(owns & Rt & DelOwned);exists owns;exact(conj Rt(proj1(DelOwned ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z SmallC High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & SmallC & High & Eq)].
+ destruct C as(other & Ro & DelOwned);exact(proj2(DelOwned ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z SmallC High)).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact RowsT.
+ intros r I region len c z Alloc Seg;exact(Safe r (proj2(Both r I)) region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.
End Qz255d.

Module Qz255e.
Import Qz1a62 Qz1a61 Qz1a60 Qz45e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qzd80 Qz2c1 Qz1a5c Qz2132 Qz2167 Qz1f1b Qz2131 Qz1a6c Qz1a82 Qz2142 Qz213d Qz2169 Qz1a7e Qz1a72 Qz216c Qzd6e Qzd77 Qz12c Qzd Qz257 Qzb Qzd7d Qz172d Qz172c Qz172f Qz1738 Qz170b Qz1a9c Qz96 Qz9af Qzd6c Qz162b Qz1210 Qz1e Qz15ea Qz1612 Qz2ef Qzd78 Qzb1 Qz1d0 Qza0 Qzf0f Qz1a71 Qz1620 Qz1607 Qz160e Qz1605 Qz11b7 Qzdff Qzd81 Qzf20 Qzf Qz819 Qza12 Qz1629 Qz161c Qz15f2 Qz848 Qz1a0 Qze6a Qze32 Qz179e Qz9b.
Import Qz1a8e Qz1a8f Qz22c2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import ListNotations.
Lemma storage_widen_query hp top r key:
read_query hp r key ->w2n hp<=w2n top ->read_query top r key.
Proof.
intros [High|R] H;[left;exact High|right;exact(widen_resident_read_key hp top r key R H)].
Qed.

Theorem query_outer_jset {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->heap_ptr_at s hp ->truncate_row s hp outer ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n log+journal_bytes<=w2n(table_address outer) ->read_query hp outer key ->
gas_cell s tx 32=Word(table_address outer) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Row PL Before After Bo Arr FloorLo Far Early Slot J Cap T K V Run.
pose proof(proj1(proj1 P))as(h & _ & _ & _ & Ptr & _ & Lim & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
pose proof(w2n_lt hp)as Dim.
destruct(typed_jset_writer_frame _ s s t hp log outer key value ret Row M H Lim ltac:(lia) J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=heap_next hp(n2w(table_bytes outer)))in *.
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top _
M P H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf)as Pen.
assert(Se:gas_cell en tx 32=Word(table_address outer)).
{ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia]. }
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:truncate_row en top outer).
{ apply(truncate_row_raise_bound en hp top outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Row De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp outer b len Row Seg).
pose proof(journal_before_linked_row s hp log outer Row Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Q:query_tx_key en(table_address outer)key).
{ exists top,outer;split;[exact Hen|split;[reflexivity|split;[exact R|]]].
exact(storage_widen_query hp top outer key Early (proj1 Span)). }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Fr).
exact(beacon_query_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 32 20 24 8)(table_address outer)key value rv (path_mapped _ _ _ _ M At) Pen
ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate) Se Q Te Ke Ve Ev).
Qed.
Theorem query_storage_miss {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp target kb registry key:
let P:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->P s ->transaction_storage_directory s tx hp log kb target registry ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
read_query hp target key ->has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
evaluate(storage_write_miss,s)=(None,t) ->P t.
Proof.
intros P M (Pair & Orders) (_ & (_ & Slot) & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _) PL Before After Bo Arr FloorLo Early T K Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Pen:P en).
{ split.
- refine(beacon_journal_transfer s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp h
M Pair H He A ltac:(lia) Before After ltac:(lia) FloorLo _ _ _ _ _ Dom Byte (fun a Bound _=>Old a Bound)).
+ left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity.
+ rewrite Gl;apply(ctor_globals s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(ctor_globals s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(ctor_catalog_keys s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ intros [];rewrite Gl;apply(ctor_catalog_keys s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc|cbn;tauto|exact M|exact Alloc].
- exact(driver_orders_low head s en bs pl rows n bo arr tx log buf msg fence first packet stop hp H Old (proj1 Pair) Orders). }
pose proof(proj1 Pair)as(u & _ & _ & _ & Pu & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(eq_trans(eq_sym H)Pu)as Eq;injection Eq as <-.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
refine(query_outer_jset head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h target key hp rv
Me Pen He Re PL Before After Bo Arr FloorLo Far (storage_widen_query hp h target key Early ltac:(lia)) _ _ _ Tab Key Val Ev).
- unfold gas_cell;rewrite Old;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.

Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.

Theorem query_selected_state {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=lo ->read_query hp outer target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M Gs (prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice) PL BLog After Bo Arr FloorLo Above Low Addr K Table Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).

set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(match Low with
| or_intror Q => outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro
(or_intror Q) Table Addr Group Diff Bounds Log Sel
| or_introl Hi => scratch_outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro
(proj1 Hi) (proj2 Hi) Table Addr Group Diff Bounds Log Sel
end)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Checked;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
pose proof(query_storage_miss head s u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer kb registry target
M Gs Live PL BLog After Bo Arr FloorLo Low Table Addr Sel)as GuState.
assert(Ex:inner_extended u bs pl rows n bo arr tx log builder msg fence first (src::items)).
{ refine(extended_after_write s u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm h (src::items)(row::rest)
Lay BLog After PtrU Keep _ _ _).
+ apply(group_sub u h owns(src::row::(items++rest)));[|exact Gu].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
}
destruct(runtime_tables_with_packet u bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 GuState)))as(h' & os & fs & ws & Lu).
pose proof(proj1 Lu)as Hu;pose proof(eq_trans(eq_sym PtrU)Hu)as Eq;injection Eq as <-.
pose proof(proj2(inner_extended_sep u bs pl rows n bo arr tx log builder msg fence first _ src Ex (or_introl eq_refl) h os fs ws Lu))as Sep.
pose proof Lay as(_ & _ & _ & _ & _ & _ & End & Bound & _).
exact(beacon_value_publication head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h os fs ws src kb ret
(mapped_preserved _ _ _ _ Sel M) GuState PtrU Ready PL BLog After Bo Arr FloorLo ltac:(rewrite New;lia) Lu Sep
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
pose proof(proj2(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first items r Ext Iq hp old fresh warm Lay))as Sep.
pose proof(PF (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as Bound.
pose proof(runtime_lookup_layout_frame s u bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay H Al
(conj(N.le_refl _)Fit) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Lu.
exact(beacon_value_publication head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp old fresh warm r kb ret
M (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s u eq_refl Gs)
H (truncate_row_frame s u hp r eq_refl Tr) PL BLog After Bo Arr FloorLo ltac:(lia) Lu Sep J Cap T Ku Tail).
Qed.

Theorem resident_selected_state {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=lo ->resident_read_key hp outer target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M Gs Rows Sel PL BLog After Bo Arr FloorLo Above Low.
exact(query_selected_state head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Sel PL BLog After Bo Arr FloorLo Above (or_intror Low)).
Qed.
End Qz255e.

Module Qz255f.
Import Qz9f8 Qz8a6.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1f0e Qz1cdf Qz22cc Qz255e Qz24ba Qz1f5c Qz2146 Qz1f18 Qz2118 Qz1a6c Qz1a70 Qz2350 Qz2355 Qz1a82 Qz2175 Qz213d Qz1d89 Qz1f3b Qz212b Qz9cc Qzd77 Qzd Qz257 Qzb Qz45e Qz1a9c Qz26 Qzd6c Qzeba Qz1886 Qz1e Qz95b Qz1abf Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz1170 Qza0 Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz161c Qz848 Qz1a0 Qz89e Qz1ccd Qz1847.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem resident_placed_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz26.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1e3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz1886.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen (function_body guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account_optional,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem created_placed_selection input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
created_key s bs tx msg fence first target ->read_indexes s bs tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed s ws bs ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\preserves_reservations s en bs tx msg fence first /\cache_placed en ws bs /\
cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Work Placed Cache Run Time.
pose proof(path_mapped _ _ _ _ Map (Qz1e3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
pose proof(preserve_reservations_frame s account bs tx msg fence first Entry)as Pre.
destruct(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target Pre Created)
(read_indexes_state_frame s account bs tx Entry Ix))as(Phase & Block).
destruct(resident_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qz1e3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:preserves_reservations s after bs tx msg fence first).
{ apply(preserve_reservations_trans s account after bs tx msg fence first (preserve_reservations_frame s account bs tx msg fence first Entry)).
exact(resident_reservations input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qz1e3.reached_trans _ _ _ _ _ _ (Qz1e3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase
Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))). }
destruct(resident_placed_cache input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Sys (Qz1e3.reached_trans _ _ _ _ _ _ Path At) U P Read ltac:(lia) Work ltac:(lia) target
Phase
Block Arg
(cache_frame_eq s account ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Entry Cache)
(cache_placed_eq s account ws bs Entry Placed))as(Pa & Ca).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(preserve_reservations_trans s after x bs tx msg fence first Save (preserve_reservations_frame after x bs tx msg fence first E))|].
split;[exact(cache_placed_eq after x ws bs E Pa)|].
split;[exact(cache_frame_eq after x ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first E Ca)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem created_storage_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed y ws bs ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\exists next,R z next /\cache_placed z ws bs /\
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first /\storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
destruct(created_placed_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Addr Arg Work Placed Cache Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Pe & Ce & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target Save Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
pose proof(resident_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(sstore_cache_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>or_intror (or_intror Query)) Update Gf We)
as(_ & next & Wf & Pf & Cf & Gap).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(cache_placed_eq fin z ws bs Frame Pf)|].
split;[exact(cache_frame_eq fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qz255f.

Module Qz2560.
Import Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qz22cc Qz255e Qz24ba Qz1a6c Qz1a70 Qz24ca Qz1d89 Qzd77 Qzd Qzb Qz45e Qz1a9c Qzd6c Qz1e Qz7ca Qz1d0 Qz1170 Qzf20 Qzf Qza12 Qz15 Qz848 Qz1a0 Qz89e Qz1847.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem created_storage_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
runtime_tables_owning y bs tx msg fence first X ->(forall q,List.In q L ->apart_from X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
runtime_tables_owning z bs tx msg fence first X /\exists next,R z next /\(forall q,List.In q next ->apart_from X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(created_reserved_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target Save Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
pose proof(resident_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(sstore_reserved_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X
(Save X RY) Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>or_intror(or_intror Query)) Update Gf We)
as(RF & next & Wf & Apart).
split;[exact(preserve_reservations_frame fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qz2560.

Module Qz2561.
Import Qz1ab9 Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qz1f0e Qz1cdf Qz1f5c Qz22ad Qz2118 Qz1a6c Qz2117 Qz24aa Qz255b Qz24b4 Qz24b5 Qz1a82 Qz1f55 Qz214d Qz214e Qz2155 Qz2179 Qz1d89 Qz1f3b Qz10bb Qzd77 Qz12c Qzd Qzb Qz45e Qz1a9c Qz136 Qzd6c Qzf33 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz1e3 Qzf Qz1029 Qz15 Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem readable_sstore_placed_original input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz1d0.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Slab & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Ph
(fun a L H=>Slab a ltac:(lia) H))as Pc.
destruct(readable_original_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep K88 ltac:(lia) PW Pc Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(Pz & next & Cz & GapZ & LocZ & Carry).
split;[exact Pz|exists next;split;[exact Cz|split;[exact GapZ|split;[exact LocZ|]]]].
intros base Hbase;apply(Carry base).
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.

Theorem readable_sstore_placed_reads input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
readable_block x bs target ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(readable_sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
destruct(readable_beacon_get_storage_original input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr (All _ _ Visit) Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep OriginHead InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(readable_original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof(readable_block_frame x z bs target (eq_sym Close) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
destruct(readable_get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ K88 ltac:(lia) PW (cache_placed_eq z c ws bs Close Pz) LocZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time)as(PlacedOut & nextOut & CacheOut & GapOut & LocOut & Second).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase X Clear FitX.
refine(Second base _ X (First base _ X Clear FitX) FitX).
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Original Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.
End Qz2561.

Module Qz2562.
Import Qz1ab9.
Import Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qz2162 Qz1f0e Qz1f0d Qz1cdf Qz1f19 Qz24c3 Qz24bd Qz22cc Qz1f5c Qz22ad Qz1d8a Qz1f18 Qz2118 Qz1a6c Qz2117 Qz24aa Qz24bb Qz2561 Qz1a82 Qz1f31 Qz1f55 Qz2150 Qz2165 Qz2151 Qz2154 Qz1d89 Qz1f3b Qz1f38 Qz1f5e Qz2180 Qzd77 Qz12c Qzd Qzf2b Qz37d Qz1727 Qz45e Qz1a9c Qz136 Qz169f Qzd6c Qz1c45 Qzf33 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qz1170 Qz1e3 Qzf Qz1029 Qz15 Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem created_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
created_key h bs tx msg fence first target ->remaining_links h tx ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx /\
cache_placed x0 ws bs /\exists next,
cache_prefix x0 ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun u:state 64 HostMemory=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx /\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix & Px & row & Cx & Sx).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj (read_indexes_state_frame x y bs tx Eq Ix)
(conj (cache_placed_eq x y ws bs Eq Px) (ex_intro _ row(conj
(cache_frame_eq x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx) Sx)))))).
- intros x y Mx Op (Gx & Rx & Ix & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
2:{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl. }
exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z ->Inv z)
by(intros ((A & B) & F) Cz;exact(conj A(conj B(conj (F Ix) Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & L).
apply(Keep (conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)
as(Wz & _ & _ & _ & Cz).
split.
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ pose proof(created_before_current input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as Created.
assert(Kx:readable_block x bs target).
{ destruct(proj2(created_key_reads x bs tx msg fence first target Created Ix))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(created_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Created Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
Qed.
End Qz2562.

Module Qz2563.
Import Qz1ab9.
Import Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qz2166 Qz24a0 Qz1f0e Qz1cdf Qz1f19 Qz24c3 Qz24b6 Qz24bd Qz22cc Qz255f Qz2560 Qz2562 Qz24bf Qz1f5c Qz22ad Qz1d8a Qz1f18 Qz2118 Qz1a6c Qz24aa Qz24bb Qz24bc Qz1a70 Qz1a82 Qz1f31 Qz1f55 Qz214d Qz214e Qz2150 Qz2165 Qz2151 Qz22bc Qz2154 Qz217c Qz1d89 Qz1f3b Qz1f38 Qz24a6 Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qzf2b Qz37d Qz1727 Qz45e Qz1a9c Qz136 Qz169f Qzd6c Qz483 Qz1c45 Qzf33 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qz1170 Qza0 Qz1e3 Qz1a68 Qzf20 Qzf Qza12 Qz1029 Qz15 Qza01 Qz84f Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem saved_before_current input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
created_key h bs tx msg fence first target ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
preserves_reservations h x bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Created Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(before_original_pending head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Visit Called)as Pre.
destruct(readable_saved_original_reservations input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh Visit Called Enter Read Tz)as(Tu & Step).
exact(preserve_reservations_trans h u x bs tx msg fence first (Pre Tu)
(preserve_reservations_trans u z x bs tx msg fence first Step (preserve_reservations_frame z x bs tx msg fence first Close))).
Qed.
Theorem created_reserved_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
created_key h bs tx msg fence first target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
runtime_tables_owning h bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
G t /\runtime_tables_owning t bs tx msg fence first X /\exists L,R t L /\(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(RO:=fun u:state 64 HostMemory.HostMemory=>runtime_tables_owning u bs tx msg fence first X).
set(Inv:=fun u=>G u /\RO u /\exists L,R u L /\(forall q,List.In q L ->apart_from X q)).
refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(conj RH(ex_intro _ items(conj Rh Away0)))) Run Good Time).
- intros x y Mx Op (Gx & RX & L & Rx & Ax).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx) Ax)].
destruct Op as(Gl & Dm & B & W).
refine(runtime_tables_heap_frame x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & RX & L & Rx & Ax) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->preserves_reservations x z bs tx msg fence first ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia) Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(storage_warm_reservations head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body X (preserve_reservations_frame x e bs tx msg fence first eq_refl X RX)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(proj2(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
pose proof(saved_before_current input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as PreC.
pose proof(created_key_keep h x bs tx msg fence first target PreC Position)as Created.
apply Keep.
2:{ exact(proj2(created_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Position (fun _=>PreC) Gh Rh At Here En Body Bound Ix)). }
destruct(created_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Created Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(created_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
destruct(created_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Ph Loc Marks Gh Rh Ih Run Time At Here)as(_ & Pre).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(created_storage_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & _).
destruct(created_storage_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg
(preserve_reservations_frame x y bs tx msg fence first eq_refl X RX) Away0 Kpl Older Above Packet Body Bound)as(RZ & next & Wz & SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz2563.

Module Qz2564.
Import Qz1ab9 Qzeba.
Import Qz9f8 Qz8a6.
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

Import extra.
Import Qz2166 Qz1f0e Qz1cdf Qz21ff Qz2563 Qz22cc Qz24c6 Qz24c7 Qz24bf Qz1f5c Qz22ad Qz1d97 Qz1f18 Qz2118 Qz212a Qz1a6c Qz24aa Qz24b4 Qz24bb Qz24b5 Qz1a70 Qz1a82 Qz1f0f Qz1f55 Qz214d Qz2144 Qz214e Qz22a5 Qz22bc Qz217c Qz2155 Qz1f3f Qz22d2 Qz1d89 Qz1f3b Qz1cdc Qz1f5e Qz212b Qz10bb Qzd77 Qz12c Qzd Qz257 Qz1622 Qz13eb Qz170d Qz1710 Qz1727 Qz1717 Qz1715 Qz45e Qz1a9c Qz200 Qz136 Qz1bc3 Qz169f Qzd6c Qz1624 Qzf33 Qz1e Qz1ac2 Qz2ef Qz7ca Qzf0e Qz1dd Qz9ab Qz1d0 Qza14 Qz130e Qz1170 Qza0 Qza1 Qz1e3 Qz1623 Qzf20 Qzf Qza12 Qz1029 Qze74 Qz15 Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem created_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
created_key s bs tx msg fence first target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
startup_stack t ev rec /\runtime_tables_owning t bs tx msg fence first X /\
exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0 Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz9ab.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>runtime_tables_owning t bs tx msg fence first X /\(forall q,List.In q items ->apart_from X q)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX & AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Position)as Created.
destruct(proj2(created_key_reads h bs tx msg fence first target Created (read_indexes_state_frame s h bs tx Eq Reads)))
as(hq & item & Pq & Sq & Rq & Wq & Qr).
assert(BlockKey:readable_block h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Qr)))))).
destruct(created_reserved_exit input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep Created (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End
(preserve_reservations_frame s h bs tx msg fence first Eq X RX) Away0)
as(Gy & RY & L0 & Ry & Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top & _ & _ & _ & H & A & Lim & _).
refine(owning_heap_frame y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(readable_sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(readable_sstore_prelude h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(readable_original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(readable_original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(created_current_word input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(created_write_records input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Created PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as((Gx & Rx & Ix & _) & Pre).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(created_key_keep h c bs tx msg fence first target
(preserve_reservations_trans h x c bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx))
(preserve_reservations_frame x c bs tx msg fence first eq_refl)) Created)as Kc.
exact(created_set_storage_word input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib HandlerNib Kc (read_indexes_state_frame x c bs tx eq_refl Ix) Addr KeyArg Call Bound
(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En) Fr (startup_stack_frame_eq x c ev rec eq_refl Px) Sx BelowSp High).
Qed.
End Qz2564.

Module Qz2565.
Import Qz1ab9.
Import Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qz2166 Qz1f0e Qz1f0d Qz1cdf Qz1f19 Qz24c3 Qz24bd Qz22cc Qz255f Qz2562 Qz24bf Qz1f5c Qz22ad Qz1d8a Qz1f18 Qz2118 Qz1a6c Qz2117 Qz24aa Qz24bb Qz2561 Qz1a70 Qz1a82 Qz1f31 Qz1f55 Qz214d Qz214e Qz2150 Qz2165 Qz2151 Qz22bc Qz2154 Qz217c Qz1d89 Qz1f3b Qz1f38 Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qzf2b Qz37d Qz1727 Qz45e Qz1a9c Qz136 Qz169f Qzd6c Qz483 Qz1c45 Qzf33 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qz130e Qz1170 Qza0 Qz1e3 Qzf Qz1029 Qz15 Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem created_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
created_key h bs tx msg fence first target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\exists L,R t L /\cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun (u:state 64 HostMemory) L=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\exists L,R u L /\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Good Time).
- intros x y Mx Op (Gx & L & Rx & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+ exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & L & Rx & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z items ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+ apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
+ apply W;right;lia.
+ apply W;left;destruct Order;lia. }

+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
pose proof(created_before_current input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as Created.
assert(Kx:readable_block x bs target).
{ destruct(proj2(created_key_reads x bs tx msg fence first target Created Ix))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(created_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Created Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(created_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
destruct(created_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Ph Loc Marks Gh Rh Ih Run Time At Here)as(_ & Pre).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(created_storage_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & next & Wz & Pz & Cz & Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz2565.

Module Qz2566.
Import Qz1ab9 Qzeba.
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

Import extra.
Import Qz2166 Qz1cd1 Qz1f0e Qz1f0d Qz1cdf Qz21ff Qz22cc Qz24c6 Qz2565 Qz24c7 Qz24bf Qz1f5c Qz22ad Qz1d97 Qz1f18 Qz2118 Qz212a Qz1a6c Qz2117 Qz24aa Qz24b4 Qz24bb Qz24b5 Qz1a70 Qz1a82 Qz1f0f Qz1f55 Qz214d Qz2144 Qz214e Qz22a5 Qz22bc Qz217c Qz2155 Qz1f3f Qz22d2 Qz1d89 Qz1f3b Qz1cdc Qz1f5e Qz212b Qz10bb Qzd77 Qz12c Qzd Qz257 Qz1622 Qz13eb Qz170d Qz1710 Qz1727 Qz1717 Qz1715 Qz45e Qz1a9c Qz200 Qz136 Qz1bc3 Qz169f Qzd6c Qz1624 Qzf33 Qz1e Qz2ef Qz7ca Qzf0e Qz1dd Qz9ab Qz1d0 Qza14 Qz130e Qz1170 Qza0 Qza1 Qz1e3 Qz1623 Qzf Qz1029 Qze74 Qz15 Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
created_key s bs tx msg fence first target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
G t /\startup_stack t ev rec /\exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz9ab.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=> G x /\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items)).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W (Gx & H);split.
{ destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & (Gt & Qt)) & St).
split;[exact Gt|split;[exact St|]].
exists L;exact(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Position)as Created.
destruct(proj2(created_key_reads h bs tx msg fence first target Created (read_indexes_state_frame s h bs tx Eq Reads)))
as(hq & item & Pq & Sq & Rq & Wq & Qr).
assert(BlockKey:readable_block h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Qr)))))).
destruct(created_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep Created (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End)
as(Gy & L0 & Ry & Py & next & Cy & Sn & Locations & Carry).
split.
{ exists L0;split;[exact Ry|split;[exact Gy|]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(readable_sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(readable_sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(readable_original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(readable_original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(created_current_word input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(created_write_records input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Created PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as((Gx & Rx & Ix & _) & Pre).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(created_key_keep h c bs tx msg fence first target
(preserve_reservations_trans h x c bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx))
(preserve_reservations_frame x c bs tx msg fence first eq_refl)) Created)as Kc.
exact(created_set_storage_word input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Kc (read_indexes_state_frame x c bs tx eq_refl Ix) Addr KeyArg Call Bound
(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En) Fr (startup_stack_frame_eq x c ev rec eq_refl Px) Sx BelowSp High).
Qed.
End Qz2566.

Module Qz2567.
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
Import list.
Import pan_commonProps.
Import Qz1f6b Qz1f6e Qz18d2 Qz1ba7 Qz1569 Qz1a6f Qzf20 Qz1a0.
Open Scope N_scope.
Import ListNotations.

(* The owner predicate can depend on the allocation. Reconcile all
   witnesses by the row bindings before collecting the reservations. *)
Lemma collect_reservations {F}(s:state 64 F)bs tx msg fence first owns (X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,X b len ->exists Y,runtime_tables_owning s bs tx msg fence first Y /\Y b len) ->
runtime_tables_owning s bs tx msg fence first X.
Proof.
intros Seed Each.
apply(runtime_table_restriction s bs tx msg fence first (fun b len=>owns b len \/X b len) X (fun _ _ I=>or_intror I)).
apply(runtime_tables_extend s bs tx msg fence first owns X Seed).
- intros hp old fresh warm P L1 L2 L3 Gr r I b len c k Part Seg.
destruct(Each b len Part)as(Y & (h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G & _) & Member).
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst os fs ws.
exact(proj2(proj1 G r I)b len c k Member Seg).
- intros b len Part.
destruct(Each b len Part)as(Y & (h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & Member).
destruct(Bounds b len Member)as(L & K & End);split;[exact L|split;[exact K|]].
intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact End.
Qed.

Lemma reserve_active_packet {F}(s:state 64 F)bs tx msg fence first ev rec tail:
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first (packet_allocations s ev).
Proof.
intros(owns & R & Del) Log.
apply(collect_reservations s bs tx msg fence first owns _ R).
intros b len [D|(l & c & Slot & Data & Size & Small & Low & ->)].
- exists owns;exact(conj R(proj1(Del ev rec (or_introl eq_refl) b len D))).
- exact(proj2(Log l b c Slot Data Size Small Low)).
Qed.
End Qz2567.

Module Qz2568.
Import Qz9f8 Qz8a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz255a Qz24c2 Qz2564 Qz2566 Qz24c7 Qz1f6f Qz2262 Qz21ce Qz2331 Qz1d97 Qz20a4 Qz2257 Qz1a6c Qz24aa Qz2567 Qz1f74 Qz22a5 Qz1f3b Qz1f5d Qz1f5e Qzd77 Qz1c10 Qzd Qz1622 Qz1b30 Qz45e Qz1935 Qz2031 Qz1f6e Qzda6 Qz200 Qz96 Qz1b20 Qzd9f Qzd6c Qz1ae7 Qz1e Qz13b8 Qz1b17 Qz7ca Qz1d0 Qz1170 Qz1ba7 Qzf Qz15 Qza01 Qz1847.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem created_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->created_target s ev bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof Target as(pm0 & addr0 & P0 & C0 & K0 & Linit).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))
as(cm & target & Ptr & Cell & SlotSafe & Account).
rewrite Ptr in P0;injection P0 as <-;rewrite Cell in C0;injection C0 as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(created_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as((Et & _) & RT & advanced & RowsT & Apart).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Limit watch Owned High)
as(_ & Hand & _ & Level & _).
refine(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand)).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(active_cell_shape_hp s ev rec hp _ (full_pair s ev rec Full) Fr Hp Owned)as[H|[H|[H|H]]];
try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(allocated_packet_ranges s bs tx msg fence first ev rec tail hp Hp C (Res ev E) _ _ Old))|].
exists(packet_allocations s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae);destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.
End Qz2568.

Module Qz2569.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qz213c Qz22c2 Qzb Qzd6c Qz1e Qz1620 Qzd81 Qzf Qz819 Qza12 Qz161c Qz1a0 Qze32 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Definition mixed_query {F}(s:state 64 F) hp r key :=
storage_query_at s hp r key \/ (w2n heap_limit<=w2n key /\w2n key+table_bytes r<=dimword 64).

Theorem mixed_miss_group {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->has_word s(strlit "key")valuekey ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.

destruct Q as[Q|[High End]].
- exact(miss_group s t hp log target key valuekey ret owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run).
- exact(scratch_miss_group s t hp log target key valuekey ret owns peers M H Base Al Fit J Cap Tr High End T K Group Ne Bounds Log KV Guard Run).
Qed.
End Qz2569.

Module Qz256a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qz2173 Qz1cd1 Qz1f0b Qz1cdf Qz1f5c Qz2134 Qz213b Qz2569 Qz2142 Qz2141 Qz213d Qz1f3b Qz2172 Qz257 Qzb Qz172c Qz172f Qz1738 Qz1a9c Qz96 Qzd6c Qz1628 Qz281 Qz1e Qzf0f Qzdff Qzd81 Qzf Qza12 Qz161c Qz17b5 Qz1a0.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem mixed_selected_cache {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret ws item:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists next,(inner_extended t bs pl rows n bo arr tx log builder msg fence first next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item) /\
(forall r,List.In r items ->exists q,List.In q next /\table_address q=table_address r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next /\table_address q=hp).
Proof.
intros Cache Placed Gap RMt M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(write_cache_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb Cache Placed Gap Ext Lay)as(Gr & Bounds).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & BE & _).
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))
by exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (storage_selection_and_write,s) (proj1 M) eq_refl _ _ Run).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (src::items)(row::rest)
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia) BLog After Pt Keep _ _ _).
+ apply(group_sub t stop owns(src::row::(items++rest)));[|exact Gt].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
exists(row::rest);split.
+ refine(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (row::rest) active
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia) BLog After Pt Keep Gt _ _).
* intros m Im;exists m;auto.
* intros a m [<-|Ia] Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(remove_spec _ _ _)Ia))Im)].
+ split.
* intros a Ia;destruct(bool_decide(table_address a=table_address r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply remove_spec;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
* intros last C Two.
pose proof(hit_ordered s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I))))) Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After) Pair K Q Updates Run)as(Ct & Room & _).
unfold journal_key in C;rewrite Ct in C;injection C as <-.
rewrite frame_slot_offset in Two by(change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia);lia.
Qed.
End Qz256a.

Module Qz256b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz2569 Qzd Qzb Qz15f5 Qzf92 Qz1610 Qze35 Qz15f6 Qzf91 Qz15fd Qz15f1 Qz1e Qze4e Qzf94 Qza0d Qzf Qz834 Qza12 Qz1611 Qz1a0 Qza0c Qze32 Qz15fc Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem valued_set_high_key {F}(s t:state 64 F)hp r key w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let bits:=(n2w size*n2w 8)%w in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->owned_terminal_table s tab bits owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(Qze35.relocated_row r hp nodes order)) /\
owned_terminal_table t tab bits owns.
Proof.
intros a tab size bits (Ready & Shape) Heap Al Lim High KeyFit M T K V Own Owned Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
assert(Q:external_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qza12.table_stride r)key size).
{ split;[right;auto|apply(moved_query_regions tab (array_keys a) (array_nodes a) (array_order a) (array_capacity a) (Qza12.table_stride r) key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
split;[exact(public_set_high_key s t hp r key (Word w) ret (conj Ready Shape) Heap Al Lim High KeyFit M T K V Run)|].
pose proof(proj2 Q)as Sep.

destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{
exact(empty_set_terminals s t hp r w ret owns Ready Empty M T V Own Owned Run). }
set(cap:=array_capacity a).
pose proof(row_records s r pos frontier live tag slots root bits owns Row Owned)as Alloc.
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- exact(growing_set_terminals s t hp r pos frontier live tag root key w ret owns Ready Pos Row Full Heap Lim M T K V Own Run Alloc).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(g_nongrowing_row_terminals s t r pos frontier live tag slots root w key ret owns Base An Pos Row Room Sep KeyFit M T V Own K Width Run Alloc)as(_ & Out);exact Out.
Qed.

Theorem mixed_publish_registered_table {F}(s t:state 64 F)hp outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top row,(row=outer /\top=hp \/exists nodes order,row=relocated_row outer hp nodes order /\heap_ptr_at t top /\aligned 3 top) /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior).
Proof.
intros a bits Ready H Al Fit Key M T K V Width (ns & next & N & End & Rows) Run.
assert(Old:owned_terminal_table s(table_address outer)bits(registered_storage_table(src::prior))).
{ exists ns,next;refine(conj N(conj End _));intros i v I Tag Val;destruct(Rows i v I Tag Val)as(r & In & Ptr & Wide);exists r;exact(conj(or_intror In)(conj Ptr Wide)). }
assert(New:registered_storage_table(src::prior)(table_address src))by(exists src;exact(conj(or_introl eq_refl)(conj eq_refl Width))).
destruct Key as[Key|[High EndKey]].
{ exact(publish_registered_table s t hp outer src prior key ret Ready H Al Fit Key M T K V Width
(ex_intro _ ns(ex_intro _ next(conj N(conj End Rows))))Run). }
destruct(valued_set_high_key s t hp outer key(table_address src)ret (registered_storage_table(src::prior))
Ready H Al Fit High EndKey M T K V New Old Run)as([R|(nodes & order & top & P & A & R)] & Post).
- exists hp,outer;refine(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post _)));exact(indexed_values_of_terminals t hp outer _ R Post).
- exists top,(relocated_row outer hp nodes order);split;[right;exists nodes,order;auto|].
refine(conj R(conj Post _));exact(indexed_values_of_terminals t top _ _ R Post).
Qed.
End Qz256b.

Module Qz256c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz2569 Qz22c2 Qzd Qzb Qzd6c Qz1618 Qz1e Qz1607 Qz1605 Qzdff Qzf Qz819 Qza12 Qz1a0 Qze6a Qze32 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_journal_linked_table_frame {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\(forall b n,w2n b+n<=w2n hp ->apart_from(fun c len=>c=b /\len=n)outer ->apart_from(fun c len=>c=b /\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->segment_apart b n log journal_bytes ->
apart_from(fun c len=>c=b /\len=n)outer ->contained_word b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away [Q|[High End]] M T K V Run.
- exact(journal_linked_table_frame s t hp log outer key value ret Row H Fit Bound J Cap Away Q M T K V Run).
- exact(scratch_journal_frame s t hp log outer key value ret Row H Fit Bound J Cap Away High End M T K V Run).
Qed.

Theorem mixed_journal_linked_table_peers {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->
truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(mixed_journal_linked_table_frame s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)
as(top & row & P & A & Size & Id & Width & Done & Sep & Keep).
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj Width(conj Done _)))))).
intros peer Peer Inside Apart.
assert(Single:forall b n,instance_segments peer b n ->apart_from(fun c len=>c=b /\len=n)outer).
{ intros b n Seg c len d k [-> ->] D;exact(Apart b n d k Seg D). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(raise_row_bound t hp top peer);[|exact(proj1 Size)].
apply(truncate_row_segments s t hp peer Peer D B);intros b n x Seg Cell.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n Seg)as(Low & Len & High).
apply(Keep b n x Low Len High);[specialize(Inside _ _ _ _(conj eq_refl eq_refl)Seg);unfold segment_apart in *;lia|exact(Single b n Seg)|exact Cell].
- intros b n c k Seg Target;exact(Sep b n(row_segments_below s hp peer b n Peer Seg)(Single b n Seg)b n c k(conj eq_refl eq_refl)Target).
Qed.
End Qz256c.

Module Qz256d.
Import Parameters.
Import alignment.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz256b Qz2569 Qz256c Qz12c Qzd Qzb Qz19f Qz96 Qz15fd Qzd6c Qz162b Qz15f1 Qzdec Qz162e Qz1e Qz15ea Qz1612 Qz2ef Qz1d0 Qza0 Qz1652 Qz162f Qz164a Qz1607 Qz1605 Qzd81 Qzf Qz834 Qz819 Qza12 Qz7f5 Qz1629 Qz179c Qz15f2 Qz161a Qz1a0 Qze6a Qze32 Qz179f Qz179e Qz136f Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_storage_pointer_keeps_older_region {F}(s t:state 64 F)hp log outer ptr key b n:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun c len=>c=log /\len=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")ptr ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_outer_publication,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(named_jset_run s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:mixed_query en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(mixed_journal_linked_table_frame en fin hp log outer key ptr rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(earlier_region_apart s hp outer b n Row Older)Cell).
- change(memory(state_frame en)x=memory s x);rewrite Entry;reflexivity.
Qed.

Theorem mixed_storage_miss_keeps_older_region {F}(s t:state 64 F)hp log outer key owns peers b n:
let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_write_miss,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer base len Row Seg);unfold contained_word in Cell;lia. }
assert(Q:mixed_query mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros base len c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(mixed_storage_pointer_keeps_older_region mid t next log outer hp key b n
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold contained_word in Cell;lia.
Qed.

Theorem mixed_publish_registered_journal_keys {F}(s t:state 64 F)hp log outer src prior key n ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
retained_journal_keys s log(w2n n)hp outer ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\retained_journal_keys t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_writer_frame _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:mixed_query en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(mixed_publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
split;[change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)));rewrite Frame;exact Own|].
split;[change(indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact Index|].
pose proof(jset_returns_typed_keys _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:retained_inner_layout next outer top r).
{ destruct Form as[(-> & _)|(ns & ord & -> & _)].
- unfold retained_inner_layout;repeat split;intros;auto;lia.
- apply(relocated_inner_layout fin next outer top ns ord (raise_row_bound fin stop top _ Ready(proj1 Order)));lia. }
apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top outer r (N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(retained_inner_key next outer top r k Line)|exact Keys].
Qed.

Theorem mixed_storage_miss_keeps_outer_keys {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
(mixed_query s hp outer addr) ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
retained_journal_keys s log(w2n n)hp outer ->
forall next row fresh,heap_ptr_at t next ->truncate_row t next row ->table_address row=table_address outer ->table_address fresh=hp ->table_bytes fresh=32 ->
retained_journal_keys t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(storage_miss_journal_publication s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Re:truncate_row en top outer)by(exact(raise_row_bound en hp top outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:retained_journal_keys en log(w2n n)top outer).
{ apply(retained_keys_transport s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(journal_key_region_grow hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:mixed_query en top outer addr).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left|right].
- unfold root_known_empty,gas_cell in *;rewrite(Seg(table_address outer)88);[exact Z|left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated & Fit' & Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(mixed_publish_registered_journal_keys en fin top log outer fresh rows addr n rv Re H ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) J Cap
(journal_before_linked_row s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V) FW
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia) N Pre Updates Ev)
as(q & target & Ptr & _ & _ & Id2 & Shape & _ & _ & Keys).
assert(E:heap_ptr_at fin next)by(change(heap_ptr_at(state_frame fin)next);rewrite <-Exit;exact Nt).
unfold heap_ptr_at in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
assert(Ident:target=row)by(exact(ready_instance_unique t next next target row(proj1(truncate_row_frame fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(retained_journal_keys(state_frame t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qz256d.

Module Qz256e.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import panProps.
Import Qz2c1 Qz2569 Qz2131 Qz213e Qz22c2 Qz213a Qzd6e Qz257 Qzb Qz19f Qz9af Qzd6c Qz162b Qz459 Qz1f23 Qz1e Qz1d0 Qz164a Qz160e Qzd81 Qzf Qz819 Qza12 Qz1629 Qz161c Qz15f2 Qz1613 Qz1a0 Qze32 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_outer_group {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\root_known_empty t(table_address src) /\
has_word t(strlit "inner")(table_address src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.

destruct Q as[Q|[High End]].
- exact(outer_group s t hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run).
- exact(scratch_outer_group s t hp log target key owns peers M H Base Al Fit J Cap Tr High End T K Group Ne Bounds Log Run).
Qed.

Theorem mixed_miss_ordered {F}(s t:state 64 F)tx hp log buf r prior addr key ret:
88<=w2n log ->mapped s ->transaction_storage_directory s tx hp log buf r prior ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
mixed_query s hp r addr ->has_word s(strlit "key")key ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
ordered_journal_updates storage_selection_and_write s log.
Proof.
intros Low M Dir T K Query KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Route:forall writer x,reached storage_selection_and_write s(update_body writer)x ->
reached storage_write_miss s(update_body writer)x \/ reached value_publication_tail u(update_body writer)x).
{ intros writer x At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- left;destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & c & S & D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord _)|-_=>rewrite Guard in W;injection W as <- end.
exact D.
- assert(b=u)by congruence;subst b;right;exact Rest. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_ordered s u tx hp log buf r prior addr M Dir T K Sel)as((Sets & Dels) & Loc).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segment_bounds s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[r]).
{ split;[intros q [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log r R L))|intros q p [<-|[]][<-|[]];congruence]. }

destruct(mixed_outer_group s u hp log r addr P [] M H Base Al Fit J Cap R Query T K G
ltac:(intros q I;inversion I) ltac:(intros c len [-> ->];change journal_bytes with 16777216 in *;lia)
(conj eq_refl eq_refl) Sel)
as(top & row & src & Ptr & _ & Grow & _ & _ & Created & _ & Ready & _ & Name & _).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(value_ordered u t log top src key ret (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) ltac:(rewrite Created;lia) Tail)as(VS & VD).
split;intros x At.
- destruct(Route false x At)as[A|A];[exact(Sets x A)|exact(VS x A)].
- destruct(Route true x At)as[A|A];[exact(Dels x A)|exact(VD x A)].
Qed.
End Qz256e.

Module Qz256f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qzc42 Qz256b Qz2569 Qz256c Qz12c Qzd Qzb Qz1626 Qz19f Qz96 Qz15fd Qzd6c Qz15f1 Qz1bd Qz1e Qz15ea Qz1612 Qz2ef Qz1d0 Qza0 Qzdf4 Qz822 Qz1607 Qz1605 Qzdff Qzd81 Qzf Qz834 Qz819 Qza12 Qz7f5 Qz161b Qz15f2 Qz1a0 Qze6a Qze32 Qz136f Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Permutation.
Import lemmas.
Theorem mixed_journal_publish_registered_table {F}(s t:state 64 F)hp log outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior).
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:mixed_query en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(mixed_publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)) /\indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact(conj Own Index).
Qed.

Theorem mixed_registered_publication_frames_peer {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src.
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:mixed_query en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(mixed_journal_publish_registered_table en fin hp log outer src prior key rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve W
ltac:(change(owned_terminal_table(state_frame en)(table_address outer)bits(registered_storage_table prior));rewrite Entry;exact Owned)Body)
as(top & row & P & A & Size & Id & R & O & I).
destruct(mixed_journal_linked_table_frame en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & Width & Shape & Sep & Keep).
assert(Eq:target=row)by exact(ready_instance_unique fin stop top target row(proj1 Shape)(proj1 R)ltac:(congruence));subst target.
assert(Words:forall b n x,instance_segments src b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x S Cell;pose proof(row_segments_below s hp src b n Peer S)as Bounds.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n S)as(Low & Len & High).
change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
apply(Keep b n x);try lia;try exact Cell.
- specialize(Inside _ _ _ _(conj eq_refl eq_refl)S);unfold segment_apart in *;lia.
- intros c len d size [-> ->] D;exact(Apart b n d size S D). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Linked:truncate_row t top src)by exact(raise_row_bound t hp top src(truncate_row_segments s t hp src Peer D B Words)(proj1 Size)).
assert(Z:root_known_empty t(table_address src)).
{ unfold root_known_empty,gas_cell in *;rewrite(Words(table_address src)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp src(table_address src)88 Peer(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists top,row;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
refine(conj A(conj Size(conj Id(conj(truncate_row_frame fin t top row Exit R)_)))).
split;[change(owned_terminal_table(state_frame t)(table_address row)bits(registered_storage_table(src::prior)));rewrite Exit;exact O|].
split;[change(indexed_inner_values(state_frame t)row(src::prior));rewrite Exit;exact I|].
refine(conj Width(conj Linked(conj Z(conj(Sep log journal_bytes LogTop Outside)_)))).
intros b n c len Rseg Sseg.
assert(Away:apart_from(fun d k=>d=c /\k=len)row).
{ apply Sep;[pose proof(row_segments_below s hp src c len Peer Sseg);lia|].
intros d k y size [-> ->] Target;exact(Apart c len y size Sseg Target). }
specialize(Away _ _ _ _(conj eq_refl eq_refl)Rseg);unfold segment_apart in *;lia.
Qed.

Theorem mixed_registered_publication_frames_all {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:mixed_query en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(mixed_registered_publication_frames_peer s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)
as(top & row & P & A & Size & Id & R & O & I & Width & Src & Z & Out & Pair).
destruct(mixed_journal_linked_table_peers en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Shape & Peers).
assert(Frame:state_frame fin=state_frame t)by exact(eq_sym Exit).
assert(Top:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp).
unfold heap_ptr_at in Top,P;rewrite P in Top;injection Top as <-.
assert(Eq:target=row)by exact(ready_instance_unique t top top target row(proj1(truncate_row_frame fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(truncate_row_frame s en hp peer Entry Before)Away Disj)as(Done & Sep).
exact(conj(truncate_row_frame fin t top peer Exit Done)Sep).
Qed.

Theorem mixed_register_storage_miss_peers {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,table_address src=hp /\table_bytes src=32 /\heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(fun b n=>b=log /\n=journal_bytes)src /\apart_from(instance_segments row)src /\
has_word t(strlit "inner")(table_address src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row /\apart_from(instance_segments peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer b n Row Seg);unfold contained_word in Cell;lia. }
assert(Q:mixed_query mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:apart_from(fun b n=>b=log /\n=journal_bytes)src).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid next src Ready Z)as(Src & Empty & _).
assert(Apart:apart_from(instance_segments src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(mixed_registered_publication_frames_all mid t next log outer src prior key
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(owned_terminal_segments s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair & Remain).
destruct(returning_local_call mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold has_word;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:truncate_row mid next peer).
{ apply(raise_row_bound mid hp next peer);[|lia];apply(truncate_row_segments s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp peer b n Before Seg);unfold contained_word in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End & SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(row_segments_below s hp peer b n Before Bs).
pose proof(instance_span mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qz256f.

Module Qz2570.
Import Parameters.
Import alignment.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz2c1 Qz213b Qz256d Qz2569 Qz256e Qz256f Qz2141 Qz213d Qzd6e Qz12c Qz257 Qzb Qz96 Qz15fd Qzd6c Qz162b Qz1628 Qz281 Qz1639 Qz1650 Qz1bd Qz1e Qz1934 Qzb1b Qz1d0 Qz162f Qz1608 Qz164a Qz1607 Qz1657 Qz1e3 Qzd81 Qzf20 Qzf Qz819 Qza12 Qz1629 Qz162a Qz161c Qz17a3 Qz17a4 Qz17a5 Qz15f2 Qz17b5 Qz17b3 Qz1613 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_storage_miss_rollback_directory {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->mixed_query s hp outer addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\has_word t(strlit "inner")hp /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & _);pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(journal_before_linked_row s hp log outer Row L)as Away;set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 Row)Away)|intros r q [<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(mixed_register_storage_miss_peers s t hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Owned Run)
as(top & row & src & Addr & Width & Pt & A & Grow & Id & R & O & I & W & Linked & Empty & Out & Inside & Sep & Name & Locals & Rest).
assert(Keep:forall x,contained_word tx 72 x ->memory t x=memory s x).
{ exact(mixed_storage_miss_keeps_older_region s t hp log outer addr P [] tx 72 Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold gas_cell;rewrite Keep;[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Jf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Cf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:transaction_storage_directory t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(storage_directory_miss s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(storage_miss_catalog_and_count s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt & Room & Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite <-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+ exact(storage_miss_keeps_rollback_pointers s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+ exact(mixed_storage_miss_keeps_outer_keys s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+ exact(storage_miss_extends_inner_history s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix & Sl)|[E|(r & Ir & Eq & Size)]].
+ left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+ right;left;exact E.
+ right;right;exists r;split;[right;exact Ir|auto].
Qed.

Theorem mixed_storage_selection_miss_history {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->mixed_query s hp outer addr ->
has_word s(strlit "key")key ->eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
ordered_journal_updates storage_selection_and_write s log ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+2) /\
journal_targets t log(w2n n+2)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Rsel:reached storage_selection_and_write s storage_selection s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached storage_selection_and_write s value_publication_tail u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached storage_selection_and_write s storage_write_miss s).
{ pose proof(branch_run storage_selection_guard storage_write_miss (Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))) s (n2w 1) Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached storage_selection_and_write s q st ->ordered_journal_updates q st log).
{ destruct Updates as(Sets & Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(mixed_storage_miss_rollback_directory s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query (Sub _ _ Rmiss) Sel)
as(fresh & FId & Width & Name & Nu & Room & (mid & row & srcs & Reg & Grow & Id & Du & Pu & Ku & Iu) & Hu).
assert(Fresh:registered_storage_table srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src & Ix & Addr & Size).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log outer R L))|intros r q [<-|[]][<-|[]];congruence]. }
destruct(mixed_register_storage_miss_peers s u hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(_ & _ & created & Created & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _ & _ & _ & _ & Loc & _).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:journal_targets u log(w2n n+1)(known_journal_table u tx(table_address row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite <-Next in Actual,Pu,Ku,Iu.
destruct(storage_value_rollback_directory u t tx mid log buf row srcs (n+n2w 1)%w src key ret (mapped_preserved _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart
ltac:(rewrite Addr;exact Name)ltac:(unfold has_word;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)
as(Nt & Room2 & (stop & out & last & Reg' & More & Id' & D' & P' & K' & I') & Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj (eq_trans Id' Id)(conj D'(conj _ (conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite <-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.

Theorem mixed_sstore_history {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count msg fence first owns target ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists last sources,FLOOKUP(globals t)journal_key=Some(ValWord last) /\w2n last<=journal_capacity /\
full_journal_directory t tx floor log kb address sources(w2n last) /\
journal_targets t log(w2n last)(known_journal_table t tx address sources) /\pointer_floor lo sources /\
((w2n last=w2n count+1 /\sources=registry) \/
(w2n last=w2n count+2 /\exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\sources=fresh::registry)).
Proof.
intros M Tables (N0 & Grow & Id & Live & Targets & Ptr & Keys & Inner & Low & Cover & Choice)
L After Older Buf Hp Addr K Table Query Run.
subst address.
assert(Inc:forall n:word 64,w2n n<journal_capacity ->w2n(n+n2w 1)%w=w2n n+1).
{ intros n I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;unfold journal_capacity in I;lia. }
assert(Weaken:forall rs n,full_journal_directory t tx hp log kb (table_address outer) rs n ->
full_journal_directory t tx floor log kb (table_address outer) rs n).
{ intros rs n (top & row & members & Eq & G & Rest).
exists top,row,members;exact(conj Eq(conj(N.le_trans _ _ _ Grow G)Rest)). }
pose proof Live as(_ & _ & _ & Al & _ & _ & _ & _ & (_ & _ & Each & _) & _).
destruct Choice as[Miss|(src & I & _ & Pair)].
- pose proof Tables as(top & _ & _ & _ & H & _ & _ & _ & Tx & Fst & Msg & Bound & _).
pose proof Live as(_ & _ & _ & _ & H0 & _).
unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
pose proof(mixed_miss_ordered s t tx hp log kb outer registry target kb ret L M Live Table Addr Q K Miss Run)as Updates.
destruct(mixed_storage_selection_miss_history s t bs tx hp log kb outer registry msg fence first owns count target kb ret
M Tables Live Targets Ptr Keys Inner N0 L ltac:(lia) Older (or_intror After) ltac:(lia) Table Addr Q K Miss Updates Run)
as(fresh & A & Width & C & Cap & Dir & Last).
exists ((count+n2w 1)+n2w 1)%w,(fresh::registry);split;[exact C|].
rewrite !Inc by (try rewrite Inc by lia;lia).
replace (w2n count+1+1)with(w2n count+2)by lia.
refine(conj Cap(conj(Weaken _ _ Dir)(conj Last(conj _ _)))).
+ apply pointer_floor_cons;[exact Low|now rewrite A].
+ right;split;[reflexivity|exists fresh;auto].
- destruct(Each src I)as(Tr & Earlier & Floor & _).
pose proof Live as(_ & _ & _ & _ & Ptr0 & Fit & J & Capacity & _).
pose proof(hit_ordered s t log hp src kb ret M Ptr0 Fit J Capacity Tr Pair K Floor Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count src kb ret M Live I Targets Ptr Keys Inner
N0 L ltac:(lia) (or_intror After) Pair K (earlier_storage_key_query s hp kb src Al Tr Earlier) Updates Run)
as(C & Cap & Dir & Last).
exists (count+n2w 1)%w,registry;split;[exact C|].
rewrite Inc by exact Cap.
refine(conj _(conj(Weaken _ _ Dir)(conj Last(conj Low _))));[lia|left;auto].
Qed.
End Qz2570.

Module Qz2571.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import Qz2138 Qz216e Qz2569 Qz256c Qz12c Qzd Qzb Qz19f Qz1741 Qz1733 Qz96 Qzd6c Qzdec Qz162e Qz281 Qz1e Qz2ef Qz1d0 Qza0 Qzf0f Qz162f Qz17c3 Qz160e Qz1605 Qzf Qz819 Qza12 Qz7f5 Qz1629 Qz1a0 Qze6a Qze32 Qz17ae Qz179e Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation js:=(function_body guestFn_jset).

Theorem mixed_jset_owners {F}(s t:state 64 F)hp tx log n target key val ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address target) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
owner_hist s tx log ->owner_separated s hp tx target ->
evaluate(js,s)=(Some(panSem.Return ret),t) ->owner_hist t tx log /\
(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros M H Al Fit Low After Before J Cap Count Tr Q T K V Owners Sep Run.
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(journal_before_linked_row s hp log target Tr ltac:(lia))as Away.
pose proof(row_ordered_jset s log hp target M H Fit J Cap Tr T ltac:(lia))as U.
destruct(returning_jset_count s t hp log n _ ret M H Fit Bound J Cap Count T Run)as(Nt & Room).
destruct(typed_jset_writer_frame js s s t hp log target key val ret Tr M H Fit Bound J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & j & At & SetRun & Exit & _ & _ & _ & _ & _ & Span & _ & Names & _).
set(next:=heap_next hp(n2w(table_bytes target)))in *.
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(setter_keeps_frontier (w2n next)en fin _ (path_mapped _ _ _ _ M At)
ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
assert(Ht:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Exit;exact Pt).
destruct(mixed_journal_linked_table_frame s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(_top & _row & _ & _ & _ & _ & _ & _ & _ & Keep).
assert(Tx:apart_from(fun b len=>b=tx /\ len=72)target).
{ pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _).
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
intros b len c k [-> ->] Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia. }
destruct(mixed_journal_linked_table_peers s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(stop & row & Ps & _ & _ & _ & _ & _ & Peers).
unfold heap_ptr_at in Ps;rewrite Ht in Ps;injection Ps as <-.
assert(TxKeep:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Size;unfold gas_cell;rewrite(Keep tx 72);[reflexivity|lia|lia|lia|right;exact After|exact Tx|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact TxKeep].
intros endhp last Hp C off I.
unfold heap_ptr_at in Hp;rewrite Ht in Hp;injection Hp as <-.
rewrite Nt in C;injection C as <-.
destruct(Owners hp n H Count off I)as(peer & Slot & Ready & Gap & Hist).
exists peer;split.
- rewrite TxKeep;[exact Slot|cbn in I;intuition lia].
- split;[exact(proj1(Peers peer Ready Gap(Sep off peer I Slot Ready)))|split;[exact Gap|]].
pose proof(jset_returns_peer_keys js s s t hp log n ret target peer Tr M H Fit ltac:(lia)
J Cap Count T Ready Al Hist Low U M (reached_root _ _) Run)as Keys.
assert(Inc:w2n(n+n2w 1)%w=w2n n+1).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia. }
rewrite Inc;apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top peer peer(N.le_refl _)eq_refl);
[reflexivity|intros k Reg;exact(journal_key_region_grow next peer k top Reg More)|exact Keys].
Qed.
Theorem mixed_owner_jset_prefix {F}(s en fin t:state 64 F)hp top tx log n target key val ret:
heap_ptr_at s hp ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address target) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=journal_capacity ->
truncate_row s hp target ->mixed_query s hp target key ->
owner_hist s tx log ->owner_separated s hp tx target ->
mapped en ->heap_ptr_at en top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals en)journal_key=Some(ValWord n) ->
memaddrs en=memaddrs s ->be en=be s ->(forall a,w2n a+8<=w2n hp ->memory en a=memory s a) ->
has_word en(strlit "t")(table_address target) ->has_word en(strlit "key")key ->has_word en(strlit "value")val ->
evaluate(js,en)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->owner_hist t tx log /\
(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros H Low After Before Count Room Tr Q Owners Sep M P A Grow J Cap N D B Old T K V Run Exit.
assert(Row:forall r,truncate_row s hp r ->truncate_row en top r).
{ intros r R;apply(raise_row_bound en hp top r);[apply(truncate_row_segments s en hp r R D B)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp r b len R Seg);unfold contained_word in W;lia. }
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Tx:forall o,o+8<=72 ->gas_cell en tx o=gas_cell s tx o).
{ intros o Bound;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(O:owner_hist en tx log).
{ apply(owner_hist_keep_c s en tx log hp n top n H Count (N.le_refl _) Owners P (proj1 Grow) N D B).
- intros off r I Slot R b len x Seg W;apply Old;pose proof(row_segment_bounds s hp r b len R Seg);unfold contained_word in W;lia.
- exact Tx.
- intros i o Lt Off;unfold gas_cell;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
destruct Off;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(S:owner_separated en top tx target).
{ intros off peer I Slot R.
destruct(Owners hp n H Count off I)as(q & OldSlot & Ready & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
rewrite <-(reusable_address_unique en top top q peer (proj1(Row q Ready))(proj1 R)Eq).
exact(Sep off q I OldSlot Ready). }
assert(Qe:mixed_query en top target key).
{ destruct Q as[Q|High];[left|right;exact High].
destruct Q as[Z|(Alloc & Fit & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(mixed_jset_owners en fin top tx log n target key val ret M P A(proj2 Grow)Low After Before J Cap N(Row target Tr)Qe T K V O S Run)as(Done & Keep).
split.
2:{ intros o Size;change(gas_cell(state_frame t)tx o=gas_cell s tx o);rewrite Exit;exact(eq_trans(Keep o Size)(Tx o Size)). }
intros endhp last Hp C off I.
assert(Pf:heap_ptr_at fin endhp)by(change(heap_ptr_at(state_frame fin)endhp);rewrite <-Exit;exact Hp).
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord last))by(rewrite <-(f_equal (@globals 64 F)Exit:globals t=globals fin);exact C).
destruct(Done endhp last Pf Cf off I)as(r & Slot & R & Gap & Hist).
exists r;split;[change(gas_cell(state_frame t)tx off=Word(table_address r));rewrite Exit;exact Slot|].
split;[exact(truncate_row_frame fin t endhp r Exit R)|].
split;[exact Gap|change(retained_journal_keys(state_frame t)log(w2n last)endhp r);rewrite Exit;exact Hist].
Qed.
End Qz2571.

Module Qz2572.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qz2c1 Qz216e Qz2569 Qz2571 Qz256f Qz213e Qz2141 Qz213d Qz2170 Qzd6e Qz257 Qzb Qz1738 Qz1733 Qz1734 Qz1a9c Qz9af Qzd6c Qz162b Qz1628 Qz281 Qz1e Qzb1 Qza0 Qzf0f Qz162f Qz17c3 Qz1620 Qz160e Qzd81 Qzf Qza12 Qz1629 Qz161c Qz179c Qz15f2 Qz1a0 Qze32.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_miss_owners {F}(s t:state 64 F)tx hp log buf r prior addr key n ret:
mapped s ->transaction_storage_directory s tx hp log buf r prior ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address r) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
owner_hist s tx log ->owner_separated s hp tx r ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
mixed_query s hp r addr ->has_word s(strlit "key")key ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
owner_hist t tx log.
Proof.
intros M Dir Low After Before Count Owners Sep T K Query KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_ordered s u tx hp log buf r prior addr M Dir T K Sel)as(Updates & Loc).
destruct(storage_miss_journal_publication s u tx hp log buf r prior n addr M Dir Count Low T K Updates Sel)
as(en & fin & h & rv & Me & _ & Ev & Exit & He & Ae & Span & Je & Ce & CountE & Room & Tab & Key & Val & _ & Dom & Byte & Old).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
destruct(mixed_owner_jset_prefix s en fin u hp h tx log n r addr hp rv H Low After Before Count ltac:(lia)
R Query Owners Sep Me He Ae ltac:(lia) Je Ce CountE Dom Byte Old Tab Key Val Ev Exit)as(Ou & Tx).
destruct(returning_jset_count en fin h log n _ rv Me He(proj2 Span)ltac:(pose proof(w2n_lt tx);lia)Je Ce CountE Tab Ev)as(Cf & _).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(n+n2w 1)%w)).
{ rewrite(f_equal (@globals 64 F)Exit:globals u=globals fin);exact Cf. }
pose proof(row_segment_bounds s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[r]).
{ split;[intros q [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log r R L))|intros q p [<-|[]][<-|[]];congruence]. }
destruct(mixed_register_storage_miss_peers s u hp log r prior addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(top & row & src & Created & _ & Ptr & _ & Grow & _ & _ & _ & _ & _ & Ready & Empty & _ & _ & _ & Name & _ & Peers).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf0).
assert(Su:owner_separated u top tx src).
{ intros off peer I Slot Tr.
destruct(Owners hp n H Count off I)as(q & OldSlot & ReadyQ & Gap & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
destruct(Peers q ReadyQ Gap(Sep off q I OldSlot ReadyQ))as(Qu & _ & Apart).
rewrite <-(reusable_address_unique u top top q peer (proj1 Qu)(proj1 Tr)Eq);exact Apart. }
exact(value_owners u t top tx log (n+n2w 1)%w src key ret (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
Low After ltac:(rewrite Created;lia) ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf0 eq_refl);exact Cap)
Cu Ready (or_introl Empty) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) Ou Su Tail).
Qed.
Theorem mixed_selected_owners {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
owner_hist t tx log.
Proof.
intros M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & _ & _ & _ & Inner & _ & Cover & Choice) Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & _ & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Sep:owner_separated s hp tx outer).
{ intros off peer Io Cell R.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
apply(proj2 Gr outer peer);[apply List.in_or_app;right;exact InO|apply List.in_or_app;right;exact Ip|].
exact(fun E=>Apart off peer Io Cell(eq_sym E)). }
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
exact(mixed_miss_owners s t tx hp log kb outer registry target kb count ret M Live Low After Before Count Owners Sep Table Addr Q K Miss Run).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++(old++fresh)++warm))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
assert(Sep:owner_separated s hp tx r).
{ intros off peer Io Cell R.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
exact(proj2 Gr r peer Iq' (List.in_or_app _ _ _ (or_intror Ip)) (Ne r peer Iq Ip)). }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Ou:owner_hist u tx log).
{ intros p j Hp C off Io;destruct(Owners p j Hp C off Io)as(peer & Cell & R & Gap & Hist).
exists peer;split;[exact Cell|split;[exact(truncate_row_frame s u p peer eq_refl R)|split;[exact Gap|]]].
change(retained_journal_keys(state_frame u)log(w2n j)p peer);exact Hist. }
assert(Su:owner_separated u hp tx r).
{ intros off peer Io Cell R;exact(Sep off peer Io Cell(truncate_row_frame u s hp peer eq_refl R)). }
exact(value_owners u t hp tx log count r kb ret M H Fit Low After (proj1(Inner r I)) J Cap Count
(truncate_row_frame s u hp r eq_refl Tr)
(storage_query_at_frame s u hp r kb eq_refl(earlier_storage_key_query s hp kb r Al Tr Earlier))
T Ku Ou Su Tail).
Qed.
End Qz2572.

Module Qz2573.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd80 Qz2134 Qz213b Qz2569 Qz24b7 Qz2142 Qz2141 Qz213d Qzb Qz172c Qz172f Qz1738 Qz1a9c Qz96 Qzd6c Qz1628 Qz281 Qz1e Qzf0f Qzdff Qzd81 Qzf20 Qzf Qza12 Qz161c Qz17b5 Qz1a0.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem mixed_selected_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists next,(inner_extended t bs pl rows n bo arr tx log builder msg fence first next /\runtime_tables_owning t bs tx msg fence first X /\(forall q,List.In q next ->apart_from X q)) /\
(forall r,List.In r items ->exists q,List.In q next /\table_address q=table_address r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next /\table_address q=hp).
Proof.
intros RX Away RMt M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(reserved_before_write s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(reserved_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (src::items)(row::rest)
X Lay BLog After Pt _ RMt (fun b len a Part=>Keep b len a (or_introl Part)) _ _ _).
+ intros b len U;destruct(Bounds b len(or_intror U));lia.
+ apply(group_sub t stop owns(src::row::(items++rest)));[|exact Gt].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
exists(row::rest);split.
+ refine(reserved_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (row::rest) active
X Lay BLog After Pt _ RMt (fun b len a Part=>Keep b len a (or_introl Part)) Gt _ _).
* intros b len U;destruct(Bounds b len(or_intror U));lia.
* intros m Im;exists m;auto.
* intros a m [<-|Ia] Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(remove_spec _ _ _)Ia))Im)].
+ split.
* intros a Ia;destruct(bool_decide(table_address a=table_address r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply remove_spec;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
* intros last C Two.
pose proof(hit_ordered s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I))))) Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After) Pair K Q Updates Run)as(Ct & Room & _).
unfold journal_key in C;rewrite Ct in C;injection C as <-.
rewrite frame_slot_offset in Two by(change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia);lia.
Qed.
End Qz2573.

Module Qz2574.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1cdf Qz1f5c Qz256a Qz2570 Qz2569 Qz2572 Qz2573 Qz1f18 Qz1a6c Qz213d Qz1f3b Qzd77 Qzb Qz1a9c Qz15fd Qzd6c Qz1e Qzf20 Qza12 Qz161c.
Open Scope N_scope.


Theorem mixed_sstore_cache_post {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count ws item:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
mapped s ->G s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
G t ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
G t /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros G builder Cache Placed Gap M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(mixed_selected_cache s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret ws item Cache Placed Gap RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & Saved) & Old & New).
pose proof(mixed_selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(mixed_sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs)) State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact Gt|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,registered_storage_table registry p ->exists q,List.In q next /\table_address q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p (src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.

Theorem mixed_sstore_reserved_post {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count X:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->G s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
G t ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
runtime_tables_owning t bs tx msg fence first X /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros G builder RX Sep M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(mixed_selected_reservations s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & RT & Saved) & Old & New).
pose proof(mixed_selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(mixed_sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs)) State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,registered_storage_table registry p ->exists q,List.In q next /\table_address q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p (src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End Qz2574.

Module Qz2575.
Import Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qz1f0e Qz1cdf Qz255e Qz1f5c Qz2569 Qz2574 Qz2118 Qz1a6c Qz1a70 Qz1a82 Qz216d Qz22cf Qz24cb Qz2177 Qz213d Qz1d89 Qz1f3b Qzd77 Qz12c Qzd Qzb Qz45e Qz1a9c Qz1eda Qzd6c Qz1e Qz1abf Qz1abb Qz7ca Qz1d0 Qz130e Qz1170 Qzf0f Qzf20 Qzf Qza12 Qz15 Qz161c Qz848 Qz1a0 Qzd7b Qz89e Qz1847.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem located_selected_state {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=lo ->separated_block_account_key bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t /\ (w2n target<=w2n log \/mixed_query s hp outer target).
Proof.
intros builder G M Gs Rows Selected PL Before After O BA Low Above [Early|Hi] A K T Update.
- split;[|left;lia].
exact(beacon_selected_state head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above ltac:(lia) A K T Update).
- pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & _) & _).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(proj1 Lay)as H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
set(active:=(old++fresh)++warm).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(SizeOuter:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell s tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique s hp hp outer q (proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
split.
+ refine(query_selected_state head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above _ A K T Update).
left;rewrite SizeOuter;exact Hi.
+ right;right;rewrite SizeOuter;exact Hi.
Qed.

Theorem set_storage_located_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed y ws bs ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\exists next,R z next /\cache_placed z ws bs /\
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first /\storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_placed_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Work Placed Cache Body Bound)
as(en & fin & hp & outer & registry & count & _ & Pe & Ce & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(mixed_sstore_cache_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>Query) Update Gf We)
as(_ & next & Wf & Pf & Cf & Gap).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(cache_placed_eq fin z ws bs Frame Pf)|].
split;[exact(cache_frame_eq fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
Theorem set_storage_located_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
runtime_tables_owning y bs tx msg fence first X ->(forall q,List.In q L ->apart_from X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
runtime_tables_owning z bs tx msg fence first X /\exists next,R z next /\(forall q,List.In q next ->apart_from X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_reserved_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(mixed_sstore_reserved_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X
(Save X RY) Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>Query) Update Gf We)
as(RF & next & Wf & Apart).
split;[exact(preserve_reservations_frame fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qz2575.

Module Qz2576.
Import Qz1ab9.
Import Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qz2162 Qz1f0e Qz1f0d Qz1cdf Qz1f19 Qz1f5c Qz22ad Qz1d8a Qz1f18 Qz2118 Qz1a6c Qz2117 Qz24aa Qz24bb Qz2561 Qz1a82 Qz1f31 Qz1f55 Qz22bb Qz2150 Qz2165 Qz2151 Qz2154 Qz1d89 Qz1f3b Qz1f38 Qz1f5e Qz1f15 Qz2180 Qzd77 Qz12c Qzd Qzf2b Qz37d Qz1727 Qz45e Qz1a9c Qz136 Qz169f Qz1eda Qzd6c Qz1c45 Qzf33 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qz1170 Qzf0f Qz1e3 Qzd81 Qzf Qz1029 Qz15 Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).


Lemma located_readable_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
read_indexes s bs tx ->separated_block_account_key bs target ->readable_block s bs target.
Proof.
intros R Reads Pos.
pose proof R as(hp & _ & _ & _ & H & Al & _).
destruct(block_read_target s bs target hp H Al (located_index_key s bs pl rows n bo arr tx log builder msg fence first target R (proj2 Reads) Pos))
as(tab & Slot & h & r & Ph & Addr & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(reusable_address_unique s h h0 r r0 (proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
Qed.

Theorem located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
separated_block_account_key bs target ->remaining_links h tx ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx /\
cache_placed x0 ws bs /\exists next,
cache_prefix x0 ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun u:state 64 HostMemory=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx /\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix & Px & row & Cx & Sx).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj (read_indexes_state_frame x y bs tx Eq Ix)
(conj (cache_placed_eq x y ws bs Eq Px) (ex_intro _ row(conj
(cache_frame_eq x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx) Sx)))))).
- intros x y Mx Op (Gx & Rx & Ix & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
2:{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl. }
exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z ->Inv z)
by(intros ((A & B) & F) Cz;exact(conj A(conj B(conj (F Ix) Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & L).
apply(Keep (conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)
as(Wz & _ & _ & _ & Cz).
split.
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ pose proof(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx) Ix Position)as Kx.
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
Qed.
End Qz2576.

Module Qz2577.
Import Qz1ab9.
Import Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qz2166 Qz24a0 Qz1f0e Qz1cdf Qz1f19 Qz1f5c Qz2575 Qz22ad Qz2576 Qz1d8a Qz2118 Qz1a6c Qz24aa Qz24bb Qz24bc Qz1a70 Qz1a82 Qz24ce Qz1f31 Qz1f55 Qz214d Qz22bb Qz214e Qz2150 Qz2165 Qz2151 Qz22bc Qz2154 Qz217c Qz1d89 Qz1f3b Qz1f38 Qz24a6 Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qzf2b Qz37d Qz1727 Qz45e Qz1a9c Qz136 Qz169f Qz1eda Qzd6c Qz483 Qz1c45 Qzf33 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qz130e Qz1170 Qza0 Qz1e3 Qz1a68 Qzf20 Qzf Qza12 Qz1029 Qz15 Qza01 Qz84f Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem located_reserved_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
separated_block_account_key bs target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
runtime_tables_owning h bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
G t /\runtime_tables_owning t bs tx msg fence first X /\exists L,R t L /\(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(RO:=fun u:state 64 HostMemory.HostMemory=>runtime_tables_owning u bs tx msg fence first X).
set(Inv:=fun u=>G u /\RO u /\exists L,R u L /\(forall q,List.In q L ->apart_from X q)).
refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(conj RH(ex_intro _ items(conj Rh Away0)))) Run Good Time).
- intros x y Mx Op (Gx & RX & L & Rx & Ax).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx) Ax)].
destruct Op as(Gl & Dm & B & W).
refine(runtime_tables_heap_frame x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & RX & L & Rx & Ax) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->preserves_reservations x z bs tx msg fence first ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia) Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(storage_warm_reservations head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body X (preserve_reservations_frame x e bs tx msg fence first eq_refl X RX)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(proj2(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
apply Keep.
2:{ exact(proj2(saved_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix)). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(set_storage_located_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Position Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & _).
destruct(set_storage_located_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Position Addr KeyArg
(preserve_reservations_frame x y bs tx msg fence first eq_refl X RX) Away0 Kpl Older Above Packet Body Bound)as(RZ & next & Wz & SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz2577.

Module Qz2578.
Import Qz1ab9 Qzeba.
Import Qz9f8 Qz8a6.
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

Import extra.
Import Qz2166 Qz1f0e Qz1cdf Qz21ff Qz1f5c Qz22bd Qz2577 Qz22ad Qz2576 Qz22be Qz1d97 Qz1f18 Qz2118 Qz212a Qz22aa Qz1a6c Qz1a70 Qz1a82 Qz1f0f Qz22c3 Qz22cf Qz1f55 Qz214d Qz2144 Qz214e Qz22a5 Qz22bc Qz2154 Qz217c Qz213d Qz2155 Qz1f3f Qz22d2 Qz22d3 Qz1d89 Qz1f3b Qz1cdc Qz1f5e Qz212b Qz10bb Qzd77 Qz12c Qzd Qz257 Qz1622 Qz13eb Qz170d Qz1710 Qz1727 Qz1717 Qz1715 Qz45e Qz1a9c Qz200 Qz136 Qz1bc3 Qz169f Qz1eda Qzd6c Qz1624 Qzf33 Qz1e Qz1abf Qz1abb Qz1ac2 Qz1ac1 Qz2ef Qz7ca Qzf0e Qz1dd Qz9ab Qz1d0 Qza14 Qz130e Qz1170 Qza0 Qza1 Qz1e3 Qz1623 Qzf20 Qzf Qza12 Qz1029 Qze74 Qz15 Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
separated_block_account_key bs target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
startup_stack t ev rec /\runtime_tables_owning t bs tx msg fence first X /\
exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0 Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz9ab.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>runtime_tables_owning t bs tx msg fence first X /\(forall q,List.In q items ->apart_from X q)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX & AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(located_readable_key h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (read_indexes_state_frame s h bs tx Eq Reads) Position)as QueryH.
destruct(located_reserved_exit input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell QueryH Ch Sep Position (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End
(preserve_reservations_frame s h bs tx msg fence first Eq X RX) Away0)
as(Gy & RY & L0 & Ry & Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top & _ & _ & _ & H & A & Lim & _).
refine(owning_heap_frame y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,state_frame x=state_frame s ->beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
read_indexes x bs tx ->account_key_phase true x tx target /\account_block_key x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(located_storage_keys x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx))) Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh (read_indexes_state_frame s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(sstore_prelude h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(located_original_post input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(located_current_word input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(sstore_write_records input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Position PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix & _).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\account_block_key c bs target).
{ pose proof(read_indexes_state_frame x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(located_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc))) Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(sstore_lookup_word input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(selected_stack_word en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right]) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update)as(St & Words).
split;[exact(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish) St)|].
rewrite(f_equal (@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal (@memory 64 _) Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qz2578.

Module Qz2579.
Import Qz1ab9.
Import Qz9f8 Qz8a6.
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
Import list.
Import pan_commonProps.
Import Qz2166 Qz1f0e Qz1f0d Qz1cdf Qz1f19 Qz1f5c Qz2575 Qz22ad Qz2576 Qz1d8a Qz1f18 Qz2118 Qz1a6c Qz2117 Qz24aa Qz24bb Qz2561 Qz1a82 Qz1f31 Qz1f55 Qz214d Qz22bb Qz214e Qz2150 Qz2165 Qz2151 Qz22bc Qz2154 Qz217c Qz1d89 Qz1f3b Qz1f38 Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qzf2b Qz37d Qz1727 Qz45e Qz1a9c Qz136 Qz169f Qz1eda Qzd6c Qz483 Qz1c45 Qzf33 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qz130e Qz1170 Qza0 Qz1e3 Qzf Qz1029 Qz15 Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem located_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
separated_block_account_key bs target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\exists L,R t L /\cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun (u:state 64 HostMemory) L=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\exists L,R u L /\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Good Time).
- intros x y Mx Op (Gx & L & Rx & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+ exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & L & Rx & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z items ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+ apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
+ apply W;right;lia.
+ apply W;left;destruct Order;lia. }

+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
pose proof(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx) Ix Position)as Kx.
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(set_storage_located_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Position Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & next & Wz & Pz & Cz & Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz2579.

Module Qz257a.
Import Qz1ab9 Qzeba.
Import Qz9f8 Qz8a6.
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

Import extra.
Import Qz2166 Qz1cd1 Qz1f0e Qz1f0d Qz1cdf Qz21ff Qz1f5c Qz22bd Qz2579 Qz22ad Qz2576 Qz22be Qz1d97 Qz1f18 Qz2118 Qz212a Qz22aa Qz1a6c Qz2117 Qz1a82 Qz1f0f Qz22c3 Qz22cf Qz1f55 Qz214d Qz2144 Qz214e Qz22a5 Qz22bc Qz2154 Qz217c Qz213d Qz2155 Qz1f3f Qz22d2 Qz22d3 Qz1d89 Qz1f3b Qz1cdc Qz1f5e Qz212b Qz10bb Qzd77 Qz12c Qzd Qz257 Qz1622 Qz13eb Qz170d Qz1710 Qz1727 Qz1717 Qz1715 Qz45e Qz1a9c Qz200 Qz136 Qz1bc3 Qz169f Qz1eda Qzd6c Qz1624 Qzf33 Qz1e Qz1abf Qz1abb Qz1ac1 Qz2ef Qz7ca Qzf0e Qz1dd Qz9ab Qz1d0 Qza14 Qz130e Qz1170 Qza0 Qza1 Qz1e3 Qz1623 Qzf Qz1029 Qze74 Qz15 Qza01 Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
separated_block_account_key bs target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
G t /\startup_stack t ev rec /\exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead HeadPath Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz9ab.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=> G x /\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items)).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W (Gx & H);split.
{ destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & (Gt & Qt)) & St).
split;[exact Gt|split;[exact St|]].
exists L;exact(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(located_readable_key h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (read_indexes_state_frame s h bs tx Eq Reads) Position)as QueryH.
destruct(located_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell QueryH Ch Sep Position (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End)
as(Gy & L0 & Ry & Py & next & Cy & Sn & Locations & Carry).
split.
{ exists L0;split;[exact Ry|split;[exact Gy|]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,state_frame x=state_frame s ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
read_indexes x bs tx ->account_key_phase true x tx target /\account_block_key x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(located_storage_keys x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
(proj2(proj1(proj2 Gx))) Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh (read_indexes_state_frame s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(located_current_word input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(sstore_write_records input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Position PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix & _).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\account_block_key c bs target).
{ pose proof(read_indexes_state_frame x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(located_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(sstore_lookup_word input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(selected_stack_word en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right]) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update)as(St & Words).
split;[exact(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish) St)|].
rewrite(f_equal (@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal (@memory 64 _) Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qz257a.

Module Qz257b.
Import Qz9f8 Qz8a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz255a Qz2568 Qz2578 Qz257a Qz22d4 Qz22ad Qz1f6f Qz2262 Qz21ce Qz2331 Qz1d97 Qz20a4 Qz2257 Qz21e3 Qz1a6c Qz244b Qz2567 Qz1f74 Qz22a5 Qz1f3b Qz1f5d Qz1f5e Qzd77 Qz1c10 Qzd Qz1622 Qz1b30 Qz45e Qz1935 Qz2031 Qz1f6e Qzda6 Qz200 Qz96 Qz1b20 Qzd9f Qzd6c Qz1ae7 Qz1e Qz13b8 Qz1b17 Qz7ca Qz1d0 Qz1170 Qz1ba7 Qzf Qz15 Qza01 Qz1847.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem located_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->target_location s ev msg bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) Target)
as(cm & target & Ptr & Cell & SlotSafe & Lookup).
destruct Target as(pm & addr & Ep & Ec & K0 & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as((Et & _) & RT & advanced & RowsT & Apart).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Limit watch Owned High)
as(_ & Hand & _ & Level & _).
refine(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand)).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(active_cell_shape_hp s ev rec hp _ (full_pair s ev rec Full) Fr Hp Owned)as[H|[H|[H|H]]];
try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(allocated_packet_ranges s bs tx msg fence first ev rec tail hp Hp C (Res ev E) _ _ Old))|].
exists(packet_allocations s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae);destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.

Theorem readable_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E & _).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm & addr & Ptr & Cell & [K|K] & Place).

- refine(located_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.

- refine(created_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.
Qed.
End Qz257b.

Module Qz257c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz12c Qzd Qzb Qz1add Qz1adc Qz1adb Qz1e Qz1b21 Qzf Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.

(* With no growth the three array pointers and the capacity agree.
   At a crossing the keys start at the incoming heap cursor. *)
Theorem deletion_array_origin {F}(s t:state 64 F)(tab okeys onodes oord b ev cursor:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at s cursor ->gas_cell s ev 136=Word tab ->gas_cell t ev 136=Word tab ->
forall base len,relocated_segment t ev base len ->relocated_segment s ev base len \/w2n cursor<=w2n base.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
intros Ptr Pub Out base len (d & k & n & o & c & Sl & K0 & N0 & O0 & C0 & Bound & Low & -> & End).
rewrite Out in Sl;injection Sl as <-.
assert(Back:forall pos' next' root' tag',
linked_post t tab keys nodes ord pos' next' root' size stride cap(fun i=>0<w2n i<w2n next')tag' ->
relocated_segment s ev k len).
{ intros pos' next' root' tag' (_ & Head' & Lay' & _).
destruct Post as(_ & Head & Lay & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Kt & Nt & _ & Ot).
exists tab,k,n,o,c;refine(conj Pub(conj _(conj _(conj _(conj _(conj Bound(conj Low(conj eq_refl End)))))))).
- rewrite(proj2 Ks),<-(proj2 Kt);exact K0.
- rewrite(proj2 Ns),<-(proj2 Nt);exact N0.
- rewrite(proj2 Os),<-(proj2 Ot);exact O0.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),<-(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));exact C0. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(linked_set_step s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
left;exact(Back pos' next' root' tag' Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) ltac:(lia) Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ left;exact(Back pos next root tag Same).
+ right;destruct Post' as(_ & _ & Lay' & _).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Kt & _).
rewrite(proj2 Kt)in K0;injection K0 as <-.
unfold heap_ptr_at in Ptr;rewrite Ptr in Hpg;injection Hpg as <-;lia.
Qed.
End Qz257c.

Module Qz257d.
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
Import Qz2239 Qz257c Qz227f Qz2241 Qz2236 Qz1b0d Qz1038 Qz309 Qz12c Qzd Qz1b14 Qz1acd Qz1add Qz37d Qz170b Qz96 Qz136 Qz1b20 Qzd9f Qz1c45 Qz1e Qz7f2 Qz2ef Qz36b Qz30f Qz1d0 Qz1b21 Qzf Qz1acb Qz1029 Qz190 Qz12b Qz1a0 Qz1e2 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem deletion_call_headers {F}(s h x t:state 64 F) ev rec tx msg hp site args body ls rt ret:
mapped h ->active_child h ev ->frame_record ev ->heap_ptr_at s hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz1d0.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
log_header_frame x t ev /\
(forall base len,relocated_segment t ev base len ->relocated_segment s ev base len \/w2n hp<=w2n base).
Proof.
intros M Ev Fr H (tab & ok & on & oo & oc & size & stride & Pub & R & Order &
(l & data & n & cap & L & Vec & Low & Gap & _) & BoundRec & Above & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz1038.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(Sy hp H)as(z & Z & Le & Cover).
pose proof(heap_fold y cursor z Py Z)as Id;subst z.
assert(Ry:deletion_ready y tab ok on oo oc size stride).
{ apply(bounded_deletion_frame s y tab ok on oo oc size stride R Dom).
- intros low(q & Q & Bound & _);pose proof(heap_fold s hp q H Q)as Eq;subst q.
exists cursor;exact(conj Py(conj(N.le_trans _ _ _ Bound Le)Max)).
- intros p B;exact(Keep tab Pub p (or_intror(or_intror B))). }
specialize(Above l L).
assert(High:forall p,w2n tab+88<=w2n p ->memory t p=memory x p).
{ intros p Roof.
apply(deletion_step_keep y t tab ok on oo key p oc size stride (Word val) ret Ry My T K V Run).
- change(w2n heap_limit)with scratchStart;unfold scratch_table_order in Order;lia.
- unfold table_apart,seg_apart,scratch_table_order in *;lia. }
assert(Record:forall i,i<=136 ->gas_cell t ev i=gas_cell x ev i).
{ intros i Small;unfold gas_cell;apply High.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[apply Record;lia|].
intros q S i I;unfold gas_cell in S;rewrite(Keep tab Pub _ (or_introl eq_refl))in S.
unfold gas_cell in L;rewrite L in S;injection S as <-.
unfold gas_cell;apply High;rewrite frame_slot_offset by(pose proof(w2n_lt ev);cbn in I;lia);lia.
- intros base len Seg.
destruct(deletion_array_origin y t tab ok on oo key ev cursor oc size stride (Word val) ret
Ry My T K V Run Py Slot (eq_trans(Record 136 ltac:(lia)) Slot) base len Seg)as[Prev|Fresh];[left|right;lia].
destruct Prev as(d & keys & nodes & ord & c & S & K0 & N0 & O0 & C0 & Rest).
change(gas_cell x ev 136=Word d)in S;rewrite Slot in S;injection S as <-.
assert(Header:forall i,i<88 ->gas_cell y tab i=gas_cell s tab i).
{ intros i Small;unfold gas_cell;apply(Keep tab Pub);right;right;left.
pose proof(w2n_lt ev);rewrite frame_slot_offset by lia;lia. }
exists tab,keys,nodes,ord,c;rewrite <- !Header by lia;auto 8.
Qed.
End Qz257d.

Module Qz257e.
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
Import Qz2239 Qz1b0d Qz309 Qz12c Qzd Qzb Qz1b03 Qz1b06 Qz1acd Qz1add Qz170b Qz96 Qz1e Qz1b21 Qzf Qz1acb Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A setter can modify the scratch header and its old arrays, or
   allocate fresh arrays. This footprint is independent of the client
   protecting an older word. *)
Lemma deletion_old_clear {F}(s:state 64 F) ev hp tab ok on oo oc size stride a:
heap_ptr_at s hp ->gas_cell s ev 136=Word tab ->
scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
w2n a+8<=scratchStart ->
(forall base len,relocated_segment s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
deletion_arrays_clear s tab stride a.
Proof.
intros Ptr Pub (Lo & ON & NK & KT & _) R Low Clear keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
change(w2n heap_limit)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & top & Pt & End & Limit)].
- subst ok on oo oc;unfold seg_apart;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(heap_fold s hp top Ptr Pt)as Id;subst top.
assert(Seg:relocated_segment s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _ (conj eq_refl _))))))));lia. }
specialize(Clear _ _ Seg).
unfold seg_apart;repeat split;lia.
Qed.

Theorem deletion_protected_word {F}(s x t:state 64 F)ev tx msg hp a tab ok on oo oc size stride key value ret:
heap_ptr_at s hp ->
gas_cell s ev 136=Word tab ->scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,bounded_deletion_cell s tab a ->memory x a=memory s a) ->
mapped x ->heap_in_range x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
(exists h,heap_ptr_at x h /\w2n a+8<=w2n h) ->
(forall base len,relocated_segment s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a.
Proof.
intros H Pub Order R Step Dom Keep M (h & P & Lo & Max & A) T K V Run (h' & P' & Bound) Clear.
pose proof(heap_fold x h h' P P')as Eq0;subst h'.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(heap_fold x h z P Z)as Id;subst z.
assert(Rx:deletion_ready x tab ok on oo oc size stride).
{ apply(bounded_deletion_frame s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q & Q & PriorBound & _);pose proof(heap_fold s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ PriorBound Le)Max)). }
apply(deletion_step_low x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->gas_cell x tab off=gas_cell s tab off).
{ intros off Small;unfold gas_cell;apply Keep;left.
pose proof Order as(_ & _ & _ & _ & Room);pose proof(w2n_lt ev).
rewrite frame_slot_offset by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(deletion_old_clear s ev hp tab ok on oo oc size stride a H Pub Order R
(N.le_trans _ _ _ Bound Max) Clear keys nodes ord cap A1 A2 A3 A4 Small).
Qed.
End Qz257e.

Module Qz257f.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qz21dd Qz1cdf Qz21e0 Qz1f5c Qz1f6f Qz2262 Qz21cc Qz21ce Qz20a4 Qz2257 Qz2263 Qz2259 Qz1f74 Qz1f3b Qz1f5d Qzd77 Qz362 Qz1b30 Qz1a9c Qz2031 Qz1f6e Qz96 Qzd9f Qz1c4c Qzd6c Qz1c07 Qz13b8 Qzfa Qz1b17 Qz1ba7 Qzf20 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


(* Only the rows shared by the packet and the cache witnesses must
   survive. Neither witness needs to extend the other. *)
Definition packet_layout_step kb:Prop:=
forall ws item L,cache_placed s ws bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix pre ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma common_packet_step start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_tail_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo t ->
(forall a,copy_clear ev rec a ->(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
copy_watch s pre bs tx msg fence first ev rec a) ->
packet_layout_step kb ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((Res & Pack) & Clear & Capacity) Tail Watch Step.
pose proof(proj1(proj1 X))as(E & R & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
preserves_regions s t bs tx msg fence first /\memory t x=memory s x /\active_child t ev /\
(forall L,floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall w q k,cache_prefix pre w q k bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)as(_ & Hand & _).
exact(Tail rec x Fr Gap Cls Away Hand (Watch x Cls Away Hand Cell)). }
assert(Header:owned_packet_cell s ev (ev+n2w 88)%w).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer & _ & Et & Row & CacheEnd).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(packet_headers_preserved s t ev rec Fr Full (fun x A H=>proj1(proj2(Keep x A H))))as Stable.
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(items & Rows & Apart).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L & Common & Sub).
assert(SubGap:storage_cache_gap bs pl bo tx log msg fence L item).
{ intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg). }
destruct(Step ws item L Placed SubGap Common Prefix)as(Preserved & Cached).
pose proof(CacheEnd ws item kb Cached)as Ct.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full (fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
+ exact(Row L Preserved).
+ intros r I b len c z Alloc Seg;exact(Apart r (proj2(Sub r I)) b len c z (Stable b len Alloc) Seg).
- intros e Ae (w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Ct) Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj (proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Prefix.
End Qz257f.
