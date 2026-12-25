From Candidate Require Import ProofBatch0083 ProofBatch0091 ProofBatch0095 ProofBatch0082 ProofBatch0097 ProofBatch0096 ProofBatch0094 ProofBatch0092 ProofBatch0101 ProofBatch0089 ProofBatch0044 ProofBatch0000 ProofBatch0034 ProofBatch0066 ProofBatch0053 ProofBatch0013 ProofBatch0002 ProofBatch0001 ProofBatch0065 ProofBatch0073 ProofBatch0038 ProofBatch0004 ProofBatch0064 ProofBatch0071 ProofBatch0103 ProofBatch0075 ProofBatch0102 ProofBatch0100 ProofBatch0099 ProofBatch0006 ProofBatch0030 ProofBatch0076 ProofBatch0080 ProofBatch0081 ProofBatch0021 ProofBatch0007 ProofBatch0115 ProofBatch0112 ProofBatch0024 ProofBatch0084 ProofBatch0104 ProofBatch0056 ProofBatch0039 ProofBatch0051 ProofBatch0059 ProofBatch0040 ProofBatch0057 ProofBatch0054 ProofBatch0036 ProofBatch0093 ProofBatch0088 ProofBatch0072 ProofBatch0011 ProofBatch0055 ProofBatch0063 ProofBatch0087 ProofBatch0062 ProofBatch0060 ProofBatch0010 ProofBatch0069 ProofBatch0098 ProofBatch0085 ProofBatch0025 ProofBatch0052 ProofBatch0043 ProofBatch0031 ProofBatch0023 ProofBatch0078 ProofBatch0074 ProofBatch0111 ProofBatch0109 ProofBatch0035 ProofBatch0070 ProofBatch0014 ProofBatch0003 ProofBatch0058 ProofBatch0108 ProofBatch0022 ProofBatch0077 ProofBatch0048 ProofBatch0110 ProofBatch0032 ProofBatch0012 ProofBatch0050 ProofBatch0105 ProofBatch0041 ProofBatch0027 ProofBatch0005 ProofBatch0067 ProofBatch0114 ProofBatch0029 ProofBatch0045 ProofBatch0113 ProofBatch0049 ProofBatch0028 ProofBatch0042 ProofBatch0037 ProofBatch0061 ProofBatch0106 ProofBatch0046 ProofBatch0090 ProofBatch0107.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module Qz2c80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c5b BBCopy Qz227b Qz1bf4 Qz205f Qz236a Qz22e0 Qz21e9 Qz22e5 Qz22e6 Qz22dd Qz20c8 Qz22a6 Qz2563 Qz22a7 Qz22ab Qz1f39 Qz21f8 Qz1f3a Qz8b7 Qz3 Qz450 Qz138d Qz44f Qzd7b Qz1a9 Qz4a Qz8b1 Qz23 Qzd52 Qz133e Qz18 Qz1765 Qz2c Qz5d5 Qz81 Qz5 Qz1e Qz8f2 Qz129f Qz1631.
Import Qz235a Qz2515 Qz22ec Qz2564 Qz2566.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Import BBCopy Qz2366 Qz21bc Qz2193 Qz1c09 Qz21de Qz20c3 Qz21bf Qz2617 Qz2638 Qz181e Qz21ae Qz21ab Qz2593 Qz21ad Qz235a Qz2092 Qz1bf4 Qz2060 Qz205f Qz2228 Qz21a1 Qz24d7 Qz2587 Qz2515 Qz25f1 Qz2599 Qz2539 Qz25a7 Qz259b Qz25a4 Qz21e9 Qz259f Qz2557 Qz22e5 Qz259d Qz2555 Qz22d6 Qz255b Qz1f39 Qz21a8 Qz266e Qz246f Qz1f4d Qz8b7 Qzd4 Qz3 Qz450 Qz138d Qz3c9 Qz1893 Qz189e Qz189f Qz44f Qzd7b Qz1a9 Qz4a Qz1b3 Qz1b0 Qz8b1 Qz23 Qz1aac Qzd52 Qz133e Qz1aff Qz1b51 Qz18 Qz2c Qz136c Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz129f.
Import Qz184b Qz2c74 Qz2c4f Qz2ab3 Qz2c5f Qz182c Qz31b.
Import Qz2c7f Qz200d.
Theorem sstore_body_band_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->w2n(block_key_address bs)+64<=w2n log ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low Older Above Len After Key Kpl PL Layout
(((B & Xs) & Chain) & _)
Joint Fetch Call Saved.
pose proof(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint)as ReadFacts.
destruct Joint as(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
intros Seed Room EndBuf Initial.
exact(sstore_dispatch_band ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb tab region
D M Base Root Site Time U P Sponge Nib HeadPath Kpl PL Fr Gap Align L (proj1 Ix) (proj1 Saved ev Ev) G KeyGap After O BA Low Older
(proj1(proj2 Saved)) Above ReadFacts Key Work PW Placed Location Prefix Sep Rows Len Seed Room EndBuf Initial Fetch Call).
Qed.
Import ListNotations.
Theorem band_without_sstore input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Older Above Len Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=85))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(sstore_body_band_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Nib HeadPath KeyGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G) O BA Low Older Above Len After Key Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed LogBuf EndBuf Ia).
Qed.
End Qz2c80.

Module Qz2c81.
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
Import Qz1cfc Qz2617 Qz221f Qz2680 Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qzd52 Qz18 Qz1374 Qz2ac Qz3d2 Qz31e Qz81 Qzed2 Qz1cfb Qz5 Qz670 Qzc08 Qz1010 Qz26a0 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Import Qz6f5 Qz1c4d Qz8f2 Qz2c62 Qze97 Qzd65 Qz4a Qz2c4f Qz2c4e Qz2ab3 Qz21bd Qz26ec Qz221d Qz1765 Qz1b0b Qzf0d.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruct_warm_protected head region tab (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n bs ->message_warm_order x msg ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros M B At Here En Run Low (Ord & _) (_ & _ & Bt & Tk) Gap EndBuf (Own & Old).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
assert(Key:has_word y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _).

set(X:=band_owns region bs buf).
set(O:=fun ptr size=>X ptr size \/message_table_regions bs pl rows n bo arr tx log builder fence first ptr size).
assert(RO:runtime_tables_owning y bs tx msg fence first O).
{ exact(combine_runtime_regions y bs tx msg fence first X _ (owning_state_frame x y bs tx msg fence first X eq_refl Own) RM). }
split.
- refine(runtime_subset z bs tx msg fence first X O _ (fun ptr size I=>or_introl I)).
refine(warm_address_regions y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit) _ _ _ RO).
+ right;left;left;left;split;reflexivity.
+ right;left;right;split;reflexivity.
+ right;right;split;reflexivity.
- assert(Above:w2n tx<=w2n(table_address a)).
{ rewrite TA,(proj1 Links);change(w2n msg+176<=w2n(load_table(memory y)msg 152))in Ord;lia. }
pose proof(warm_event_older y z hp a _ bs tx Mx Hp Lim Row Low ltac:(lia) ltac:(lia) Above
(warm_address_event y z ev a _ v Fr Mx Act S168 Key Run))as Keep.
intros ptr W;rewrite Keep;[exact(Old ptr W)| |].
all: destruct W as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Warm.
End Qz2c81.

Module Qz2c82.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1cfc Qz1f0b Qz229a Qz2616 Qz2618 Qz24c9 Qz2180 Qz21ab Qz2244 Qz22eb Qz182f Qz25ee Qz25ef Qz1f39 Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz1010 Qz1e.
Import Qz2617.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qz2c54 Qz2c53 Qz2c50 Qz2c4f Qz2ab3 Qz2c4d Qz8f2 Qze97 Qzf19.
Theorem destruct_getter_protected input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(readable_getter_inputs input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:has_word y(strlit "addr")key)by reflexivity.

pose proof(runtime_msg_state_frame x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)as RM.
destruct(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)as(Own & Pre).
pose proof(band_outer head y bs tab log buf Seed Pre)as Sy.
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(key_facts_of_lookup y bs tx key (proj2(proj2 I)) Mode)as(Kp & Kb).
destruct(account_band input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound RM Sponge key Kp Kb A Own Sy Gap LBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head y z bs tab log buf Pre Post)).
- destruct(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I)))as(Tx & Bl).
destruct(resident_account_band input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound RM Sponge key Tx Bl A Own Sy Gap LBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head y z bs tab log buf Pre Post)).
Qed.
End Qz2c82.

Module Qz2c83.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz4f5 Qz1cfc Qz2616 Qz2618 Qz221f Qz21ab Qz237a Qz2126 Qz1f39 Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz4a Qz23 Qzd52 Qz12bc Qz18 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qze3 Qz5 Qz1010 Qz1e Qz4f.
Import Qz2617.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qzf19 Qz2c7a Qz2c4f Qz2c66 Qz2ab3 Qz8f2 Qzdef Qze97.
Theorem alive_protected input ctxt s0 k sys (en z:S) ret lower bs pl rows n bo arr tx log buf msg fence first target head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
assert(Mid:C y).
{ exact(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_introl(conj Kp Kb)) eq_refl
(runtime_msg_state_frame en x bs pl rows n bo arr tx log builder msg fence first eq_refl Layout) Seed Gap LBuf EndBuf
(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Live)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(band_operand head y _ bs tx msg fence first region tab log buf Seed ltac:(lia) EndBuf _ Mid).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem destruct_alive_protected input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz81.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B At Here En Run Old.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(alive_protected input ctxt s0 k sys y z v lower bs pl rows n bo arr tx log buf msg fence first (ev+n2w 240)%w head region tab
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Seed Gap LBuf EndBuf (runtime_msg_state_frame x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old) Run).
Qed.
End Qz2c83.

Module Qz2c84.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz1f1a Qz1c13 Qz1cfe Qz1c46 Qzd4 Qz3 Qz1ead Qz16e8 Qz1 Qz318 Qz16a Qz184e Qz12a4 Qzd52 Qz18 Qzdf7 Qze78 Qze89 Qz123e Qze1 Qz31e Qze38 Qz81 Qz1eab Qz55 Qz5 Qz12ab Qz8f2 Qz1eb3 Qz6ac Qz173 Qz1e69.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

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


Import Qz2ac Qzefe Qz1828 Qz4a Qz6a5 Qz11ab Qz129c Qze97 Qzd60 Qzed2 Qzc08 Qz8c5 Qz2ab3 Qz2c4d Qz1edc Qz10bf Qz670 Qzd65 Qz159.
Theorem clear_prefix_band {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first root buf:
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed en bs root ->88<=w2n bs ->w2n buf<=w2n tx ->
reached clear_storage en storage_clear_delete_call caller ->
band_frame en caller bs root log buf.
Proof.
intros Map (Ready & Reads & Floor & Linked) Order Key High After (_ & _ & Bt & Tk) Low EndBuf At.
set(P:=fun s=>band_frame en s bs root log buf).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Old a A;rewrite(f_equal fst Data:memory t=memory s);exact(Old a A). }
assert(Seed:P en)by(intros a A;reflexivity).
assert(Range:forall a,protected_band bs root log buf a ->w2n bs<=w2n a /\w2n a+8<=w2n tx /\
(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a)).
{ intros a [Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site storage_clear_delete_call=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en storage_clear_delete_call caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables & Indexes & Ordered & Links & _).
pose proof(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl (conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
pose proof(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter)as Arg.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first spec tab (proj1 Tz) Member Field)
as(hp & row & H & Hi & Id & _ & R & _).
pose proof(proj1(proj2(proj2 Tz))spec tab Member Field)as Above.
subst tab.
pose proof(ready_segments_below z hp row (table_address row) 88 R (or_introl(conj eq_refl eq_refl)))as Top.
set(X:=fun b len=>b=bs /\len=w2n tx-w2n bs).
assert(A:apart_from X row).
{ intros b len c n0 [-> ->] Seg;pose proof(reusable_segment_above_address z hp row c n0 R Seg).
unfold segment_apart;lia. }
intros a B;destruct(Range a B)as(L & U & _).
refine(eq_trans _ (Live a B)).
exact(reusable_set_segment z t hp row (block_key_address bs) (n2w 1) ret R H Hi (path_mapped _ _ _ _ Map Entered) T Arg V Run bs (w2n tx-w2n bs) a
Low ltac:(lia) ltac:(lia) (proj1(apart_as_segments X row)A _ _ (conj eq_refl eq_refl)) ltac:(unfold contained_word;lia)).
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
- do 2 right;left;reflexivity. }
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intros a B;exact(eq_trans(Words a(proj2(proj2(Range a B))))(Live a B)).
Qed.
End Qz2c84.

Module Qz2c85.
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
Import Qz261c Qz216a Qz22f8 Qz2ab3 Qz2c4d Qz3 Qz1edc Qz1 Qz4a Qzd52 Qz18 Qz81 Qze97 Qz1828 Qz5 Qz670 Qzc08 Qz8f2 Qz159 Qzebc Qz4f.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Import ListNotations.

Theorem journal_write_band {F}(s t:state 64 F)bs (tx:word 64) log hp target key ret tab buf:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->
outer_seed s bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(table_address target) ->
((exists val,mixed_query s hp target key /\has_word s(strlit "value")val /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(exists root start n,mapped start /\reached root start(function_body guestFn_jdel)s /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
band_frame s t bs tab log buf.
Proof.
intros M H Fit J Cap Tr T K (_ & _ & Bt & Tk) Low Gap After EndBuf Upper Run.
assert(OH:w2n(table_address target)<=w2n hp).
{ pose proof(ready_segments_below s hp target (table_address target) 88 (proj1 Tr) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+journal_bytes):word 64)).
assert(Post:w2n post=w2n log+journal_bytes)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun (b:word 64) len=>(b=log /\len=journal_bytes) \/(b=bs /\len=w2n log-w2n bs) \/ (b=post /\len=w2n buf-w2n post)).
assert(Size:24<=journal_bytes)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,reusable_instance_ready s hp r ->w2n tx<=w2n(table_address r) ->reusable_instance_group s hp X [r]).
{ intros r R Above;split.
- intros q [<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(reusable_segment_above_address s hp r c n R Seg).
unfold segment_apart;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u [<-|[]] [<-|[]] Ne;contradiction. }
assert(Keep:forall b len a,X b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a).
{ destruct Run as[(val & Q & V & Run)|(root & start & n & Ms & At & N & Run)].
- destruct(mixed_jset_group s t hp log target key val ret X [] M H Fit J Cap Tr Q T K V
(Group target (proj1 Tr) Upper) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save.
- destruct(jdel_group root start s t hp log target key n ret X [] Ms At H Fit J Cap N Tr T K
(Group target (proj1 Tr) Upper) ltac:(intros q []) Bounds (or_introl(conj eq_refl eq_refl)) Run)
as(_ & _ & _ & _ & Save);exact Save. }
intros a [Inside|[-> | -> ]].
- apply(Keep post (w2n buf-w2n post));[right;right;auto|unfold segment_apart;lia|unfold contained_word;lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs (w2n log-w2n bs));[right;left;auto|unfold segment_apart;lia|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qz2c85.

Module Qz2c86.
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
Import Qz2c85 Qz229a Qz2ab3 Qz2c4d Qz22eb Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qz184e Qzd52 Qz18 Qz2ac Qz81 Qzed2 Qzf13 Qze3 Qz5 Qzc08 Qz1e Qz8f2 Qz6a5 Qz129f Qzd60 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.

Theorem account_journal_band (start en s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start commit en ->has_word en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->readable_key bs tx msg fence first s key ->
Rows s ->outer_seed s bs root ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->band_frame s t bs root log buf.
Proof.
intros Rows M Before Low After At Addr Site Run Fields Read R Seed Base Fit Above EndBuf.
destruct R as(prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & _) & _).
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & Gr & _).
destruct D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(commit_jset_operands en s tx Code Site Ts)as(tab & arg & value & Dom & Slot & T & K & V).
pose proof(modify_state_commit_journal_key en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
destruct(O hp rn H N 16 (or_introl eq_refl))as(r & Sr & Tr & _).
assert(Ar:table_address r=tab)by(rewrite Slot in Sr;injection Sr;auto).
subst tab.
refine(journal_write_band s t bs tx log hp r key ret root buf
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Site)) H Lim J Cap Tr T K Seed Base Fit Above EndBuf ltac:(lia)
(or_introl(ex_intro _ value(conj _ (conj V Run))))).
destruct Read as[Sep|Created].
2:{ left;right;exact(created_key_row s bs tx msg fence first key spec hp r Created Member eq_refl Slot H (proj1 Tr)). }
destruct(row_binding_member s tx tx_rows fresh spec Bind Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(reusable_address_unique s hp hp r actual (proj1 Tr)(proj1(proj1 Gr actual I)));
pose proof(proj2 Field)as B;change(gas_cell s tx 16=Word(table_address actual))in B;rewrite Slot in B;now injection B).
subst actual;change(table_bytes r=20)in Bytes.
destruct Sep as[Small|High].
- left;right;pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Layout & _) & _).
assert(SmallKey:w2n key+table_bytes r+7<=w2n(table_address r))by lia.
exact(proj2(relative_key_query s (table_address r) hp _ _ _ pos _ key _ _ Layout End Al (or_introl SmallKey))).
- right;rewrite Bytes;exact High.
Qed.

Theorem directory_journal_band (start s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:
mapped start ->reached Qz1e.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")address ->has_word s(strlit "key")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
outer_seed s bs root ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n address ->
band_frame s t bs root log buf.
Proof.
intros M At Run T K (prior & (rn & N & _ & D & _) & _) Seed Base Fit Above EndBuf Floor.
destruct D as(hp & outer & registry & _ & _ & Id & (_ & _ & _ & _ & H & Lim & J & Cap & (Tr & _) & _) & _).
subst address.
exact(journal_write_band s t bs tx log hp outer key ret root buf
(path_mapped _ _ _ _ M At) H Lim J Cap Tr T K Seed Base Fit Above EndBuf Floor
(or_intror(ex_intro _ _ (ex_intro _ _ (ex_intro _ rn (conj M(conj At(conj N Run)))))))).
Qed.
End Qz2c86.

Module Qz2c87.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz1f0c Qz1c13 Qz225f Qz229a Qz261d Qz2430 Qz22eb Qz1c32 Qz1f1e Qz225b Qzd4 Qz3 Qz1e67 Qz1eaf Qz1 Qz184e Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz1e Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Open Scope N_scope.


Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2c50 Qz2c86 Qz2c4d Qz2ab3.
Theorem commit_journal_protected (start en t:S) floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca root buf:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached Qz1e.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->read_indexes u bs tx ->transaction_fields_after_record u tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
outer_seed u bs root ->Rows v /\Cache v /\band_frame u v bs root log buf) ->
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->readable_key bs tx msg fence first en ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
outer_seed en bs root ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_frame en t bs root log buf.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run Seed BsLow GapKey Above EndBuf.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
readable_key bs tx msg fence first st ca /\Rows st /\Cache st /\band_frame en st bs root log buf).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Read & Ru & Cu & Bu);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(created_key_keep u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(transfer_data u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
split;[|intros q B;rewrite E;exact(Bu q B)].
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Read & Ru & Cu & Bu).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(account_journal_preserves start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv & Cv & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
pose proof(account_journal_band start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf ca
M Before Low After At Addr Visit Eval Ordered Read Ru (band_outer _ _ _ _ _ _ Seed Bu) BsLow GapKey Above EndBuf)as Bw.
pose proof(band_frame_trans _ _ _ _ _ _ _ Bu Bw)as Bv.
destruct Read as[Sep|Created].
+ assert(Supported:forall z hp row key,has_word u(strlit "key")key ->
reached jset u (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold has_word in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv (conj Cv Bv))))))).
+ destruct(creation_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(created_key_keep u v _ _ _ _ _ _ Own Created))(conj Rv (conj Cv Bv))))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval (band_outer _ _ _ _ _ _ Seed Bu))as(Rv & Cv & Bw).
split;[|exact(conj Rv(conj Cv(band_frame_trans _ _ _ _ _ _ _ Bu Bw)))].
destruct Read as[Sep|Created];[now left|right].
refine(created_key_keep u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 (conj C0 (fun q _=>eq_refl)))))))))as(_ & _ & _ & _ & _ & _ & _ & Result).
exact Result.
Qed.
End Qz2c87.

Module Qz2c88.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1f1a Qz1c13 Qz2624 Qz2625 Qz2626 Qz2627 Qz2628 Qz1cfe Qz22eb Qz1f1e Qz8b7 Qzd4 Qz3 Qz16e2 Qz1ead Qz1 Qz25db Qz184e Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz1eb3 Qz6ac Qz6a5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz2c50 Qz2c84 Qz2ab3 Qz2c4d Qz2c86.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L (x:S)=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb (x:S)=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(function_body guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).



(* Also used by the direct destroy_storage call in the child prelude,
   where there is no enclosing modify_state_commit. *)
Theorem clear_protected start u t ret L ws item kb root:
mapped start ->reached Qz1e.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
outer_seed u bs root ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_frame u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run Seed Low Above EndBuf.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall a b:S,memory_globals b=memory_globals a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte (Ra & Ca);split.
- refine(operand_rows a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- exact(cache_data_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(returning_storage_clear_cut u t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intros q B;now rewrite(f_equal fst Early:memory t=memory u).
- assert(Pre:P caller).
{ refine(scan_prefix_layout u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(scan_mark_layout x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered) Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z (f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz & Cz).

pose proof Init as(Ready & Reads & Floor & Links).
destruct(indexed_storage_clear_reached_call_with_message u caller storage_clear_delete_call(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
pose proof(indexed_transfer_tables_same_data caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:gas_cell z tx 32=gas_cell u tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_delete_operands u z tx (proj1(path_mapped _ _ _ _ M Visit)) Seen Ts)
as(tab & addr & _ & Slot & T & K).
rewrite <-Eq in Slot.
pose proof Rz as(prior & (rn & State) & _).
pose proof State as(_ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Field) & _) & _) & _).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
pose proof(clear_prefix_band u caller bs pl rows n bo arr tx log builder msg fence first root buf
Map Init Order Key KeyGap After Seed Low EndBuf At)as Bc.
assert(Bz:band_frame u z bs root log buf).
{ intros q B;rewrite(f_equal (@memory 64 _) Entry:memory z=memory caller);exact(Bc q B). }
pose proof(directory_journal_band start z last value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L root buf addr
M Path Eval T K Rz (band_outer _ _ _ _ _ _ Seed Bz) Low KeyGap Above EndBuf ltac:(lia))as Bl.
intros q B;rewrite(f_equal (@memory 64 _) Exit:memory t=memory last).
exact(eq_trans(Bl q B)(Bz q B)).
Qed.
Import Qz2c87 Qz2629.
Theorem commit_protected start u t ret ca L ws item kb root:
mapped start ->reached Qz1e.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->readable_key bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
outer_seed u bs root ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_frame u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order High After (RM & Index & Floor & All) Key Ru Cu Arg Read Run Seed Low Above EndBuf.
pose proof Ru as(_ & (_ & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(commit_journal_protected start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca root buf
M Visit ltac:(lia) Base Span Gap Ru Cu _ (path_mapped _ _ _ _ M Visit) RM Index Floor All Order Key Before After J Cap Arg Read Run Seed Low High Above EndBuf).
intros x y v Site R I F Links Installed Rx Cx Eval Sx.
destruct(clear_layout bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval)as(Ry & Cy).
refine(conj Ry(conj Cy _)).
exact(clear_protected start x y v L ws item kb root M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval Sx Low Above EndBuf).
Qed.
End Loss.
End Qz2c88.

Module Qz2c89.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qz1c13 Qz220f Qz2258 Qz220a Qz24cd Qz229a Qz24cf Qz2629 Qz262a Qz2616 Qz2453 Qz2618 Qz23b0 Qz21ab Qz22eb Qz2209 Qz225e Qz220e Qz182f Qz1f39 Qz262b Qz262d Qz225b Qz2151 Qz8b7 Qz3 Qz1eb6 Qz1 Qz150a Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qz11c8 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1e69 Qz1eb8 Qz1ec3.
Import Qz2617.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import Qz8b1 Qz21ad Qz159 Qzd4 Qz2c88 Qz2c53 Qz2c54 Qz2c50 Qz2c4f Qz2c4d Qz2ab3 Qz2c4e Qzf0d Qz12bc Qz1c5b Qz4a Qz229a Qz25ef.
Theorem transfer_protected input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient root region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->Step en ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,active_child origin ev) ->
outer_seed en bs root ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning en bs tx msg fence first(band_owns region bs buf) ->
runtime_tables_owning fin bs tx msg fence first(band_owns region bs buf) /\
band_frame en fin bs root log buf.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Good (ev & Ev) Seed0 BaseBs Above EndBuf Rt.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>band_frame en x bs root log buf /\ Step x /\ R x /\ transfer_step en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qz1c13.cache_prefix origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qz11c8.witness_cache_after_workspaces start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin).
2:{ destruct Done as(Band & _ & _ & W);exact(conj(proj1(proj2 W _ Rt))Band). }
apply(transfer_heap_keys en fin P value M (conj (fun q _=>eq_refl)(conj Initial(conj Live (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Bx & Old & Tables & Word);split.
{ intros a A;rewrite(f_equal fst Same:memory y=memory x);exact(Bx a A). }
split.
{ apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(transfer_trans en x y bs tx msg fence first Word (transfer_data x y bs tx msg fence first Same Domain Byte)).
- intros x (_ & _ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My (Bx & Old & (Tables & Idx & Floor & Links) & Word) Frame Upper Keys;split.
{ intros a A;destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
destruct Tables as(hp' & os & fs & wm & Ptr' & _ & _ & _ & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,Ptr';rewrite Ptr in Ptr';injection Ptr' as <-.
destruct Seed0 as(_ & _ & Bt & Tk).
rewrite Below;[exact(Bx a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte (fun a _=>Below a) Upper)
Sponge (proj1(Work ws item Prefix)) Before After Rows Cache). }
split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(transfer_trans en x y bs tx msg fence first Word (conj _ (relocation_heap x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(covered_frame x y tx msg hp top Ptr Pt (proj1 Span)
Dom Byte (marked_links x tx Links) _).
exact(record_frame_heap x y bs pl rows n bo arr tx log builder msg fence first hp Tables (proj1 Post)
Ptr Dom Byte (fun a _=>Early a)).
- intros site args Here x body ls rt r y At (Bx & Old & Tables & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\transfer_step z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ exact(conj(covered_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(getter_relocation input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(created_getter_transfer input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ assert(Bz:band_frame en z bs root log buf)by exact Bx.
pose proof(band_outer _ _ _ _ _ _ Seed0 Bz)as Sz.
pose proof(Oz _ Rt)as Rz.
pose proof(proj1 Tz)as RM.
pose proof(proj1(proj2 Tz))as Ix.
apply(band_frame_trans en z y bs root log buf Bz).
destruct Safe as[Sep|New].
- assert(Mode:lookup_key z bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key (conj RM Ix) Small)|now left]. }
destruct(key_facts_of_lookup z bs tx key Ix Mode)as(Kp & Kb).
exact(proj2(account_band input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Kp Kb Addr Rz Sz High ltac:(lia) EndBuf)).
- destruct(created_key_reads z bs tx msg fence first key New Ix)as(Tx & Bl).
exact(proj2(resident_account_band input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Tx Bl Addr Rz Sz High ltac:(lia) EndBuf)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(transfer_getter_layout input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys (reached_trans _ _ _ _ _ _ FromSys Seen) Releases Saved Run Time (Work ws item Prefix) Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(transfer_trans en x y bs tx msg fence first Word
(transfer_trans x z y bs tx msg fence first (transfer_data x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen (Bu & Old & Ready & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K)]. }
destruct(readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
assert(Both:band_frame u last bs root log buf /\Step last).
{ pose proof(transfer_table_bindings_at_reached en u move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,has_word u(strlit "addr")key /\readable_key bs tx msg fence first u key).
{ destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)]. }
destruct Addr as(key & A & Read).
split.
{ destruct(destruct_common_rows origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)
as(ws & item & L & Placed & Gap & Rest & Prefix).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
destruct(Old ws item L Placed Gap Rest Prefix)as(Rows & Cache).
exact(commit_protected bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb root
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run
(band_outer _ _ _ _ _ _ Seed0 Bu) BaseBs Above EndBuf). }
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run). }
split;[exact(band_frame_trans en u last bs root log buf Bu (proj1 Both))|split;[exact(proj2 Both)|]].
exact(conj New(transfer_trans en u last bs tx msg fence first Word Upper)).
Qed.
End Qz2c89.

Module Qz2c8a.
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
Import Qz1e51 Qz1cfc Qz2616 Qz2618 Qz24c5 Qz2253 Qz24cb Qz22eb Qz182f Qz1f39 Qz262e Qz105f Qz10d5 Qzd54 Qz8b7 Qz3 Qz17c Qz1 Qz450 Qz44f Qz1a9 Qz32a Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz18 Qzdf7 Qz2ac Qz5d5 Qz8eb Qze1 Qz31e Qz1d56 Qz81 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz8f2 Qz6ac.
Import Qz2617.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Import Qz2c89 Qz2c4f Qz2c50 Qz2c4d Qz2ab3 Qz21ad Qz8b1.
Theorem move_packet_protected input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient anchor region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,active_child origin ev) ->
outer_seed anchor bs tab ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf en ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Packet Ev Seed Low Above EndBuf (Own & Bx).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(AboveKey:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(transfer_protected input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient tab region
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0 Packet Ev (band_outer _ _ _ _ _ _ Seed Bx) Low Above EndBuf Own)as(Rt & Post).
exact(conj Rt(band_frame_trans _ _ _ _ _ _ _ Bx Post)).
Qed.

Theorem destruct_move_protected input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower anchor region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
outer_seed anchor bs tab ->88<=w2n bs ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf x ->
band_state anchor bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Good Seed Low Above EndBuf Band.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq (bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(move_packet_protected input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w anchor region tab
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Layout U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Good (ex_intro _ ev (proj1(proj1(proj1(proj2(proj2 B)))))) Seed Low Above EndBuf
(band_state_frame anchor x y bs tx msg fence first region tab log buf eq_refl Band)).
Qed.
End Qz2c8a.

Module Qz2c8b.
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
Import Qz1cfc Qz2c4f Qz2617 Qz2212 Qz2249 Qz24e2 Qz2630 Qz21fe Qz2217 Qz21ad Qz2ab3 Qz2c4d Qz24d3 Qz22eb Qz182f Qz2585 Qz1f39 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_protected input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz81.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Low EndBuf (R & _) (Rx & Old).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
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

pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Path.
pose proof(proj1(proj1 Good) ev Ev)as Res.
split.
- refine(saved_emitter input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Path Fr Ex Packet Res Header _ Call _ R).
intros owns Rt;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt))).
- apply(band_frame_trans head x z bs tab log buf Old).
intros q W.
destruct Seed as(_ & _ & BaseTab & Key).
assert(LowQ:w2n q+8<=w2n tx).
{ destruct W as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
destruct Rx as(hp & os & fs & wm & H & _ & Max & _ & T & F & G & Top & _).
refine(emitter_older_word input ctxt initial k y z ev hp v q D M0 Path Fr Ex H Max ltac:(lia) _ Call).
refine(separated_vector_frame s y ev rec l q Packet Fr Slot Header _ _).
+ change(w2n hp<=scratchStart)in Max;lia.
+ intros data cap Data Size Small Heap.
destruct(Res l data cap Slot Data Size Small Heap)as(Above & _);lia.
Qed.
End Qz2c8b.

Module Qz2c8c.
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
Import Qz2c4e Qz2c4f Qz220a Qz224d Qz2615 Qz2212 Qz2ab3 Qz2c4d Qz182f Qz1f47 Qz101e Qz2f2 Qzd4 Qz3 Qz2b5 Qz1369 Qz3e4 Qz4a Qzde Qz1376 Qz8b1 Qz1b3d Qz1983 Qz18 Qz649 Qz2ac Qz3d2 Qz31e Qz81 Qz1981 Qz1784 Qze97 Qz5 Qz64c Qz1010 Qz8f2 Qz149 Qzd3 Qz159 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Open Scope N_scope.

Import ListNotations.

Theorem deletion_call_protected {F}(s h x t:state 64 F) ev rec tail bs tx msg fence first hp site args body ls rt ret head region root log buf:
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
preserves_reservations s x bs tx msg fence first ->
band_state head bs tx msg fence first region root log buf x ->
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
band_state head bs tx msg fence first region root log buf t.
Proof.
intros Seed Lower EndBuf Pres (Rx & Old) M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101e.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & Ax).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(setter_keeps_frontier (w2n cursor)y t _ My (ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment y t _ My (ex_intro _ cursor(conj Py Ax))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

pose proof Rx as(h0 & os & fs & wm & Ptr & _ & _ & Bt & Tf & Fm & Mf & Fh & _).
unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
assert(Frame:forall a,w2n a+8<=w2n tx \/frozen_lookup x cursor bs tx msg(band_owns region bs buf)a ->memory t a=memory x a).
{ intros a A.
refine(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
(ex_intro _ cursor(conj Py _)) _).
- destruct A as[L|Fz];[lia|exact(frozen_lookup_below x cursor bs tx msg fence first _ Rx P a Fz)].
- intros data len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) data len Seg)as(O & Above).
destruct A as[LowA|(old & fresh & warm & L1 & L2 & L3 & Gr & A)];[lia|].
destruct(reserved_lookup_apart x bs tx msg fence first owns data _ (Pres owns Rt) O Above)as(h1 & old' & fresh' & warm' & H1 & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready x cursor r)by(intros r InRow;exact(proj1(proj1 Gr r InRow))).
assert(E1:old=old').
{ apply(equal_memory_rows x x cursor h1 bs _ _ _ eq_refl L1 B1);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact InRow. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows x x cursor h1 tx _ _ _ eq_refl L2 B2);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact InRow. }
assert(E3:warm=warm').
{ apply(equal_memory_rows x x cursor h1 msg _ _ _ eq_refl L3 B3);intros r InRow;[apply Rl|apply Ready];apply in_or_app;right;exact InRow. }
subst old' fresh' warm'.
exact(Apart a A).
}
split.
- refine(reserved_tables_across_layout_frame x t bs tx msg fence first cursor top _ Rx P Pt Al (conj More Cap) _ _ D Byte _).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ intros o f w O F0 W G a A;apply Frame;right;exists o,f,w;auto.
- apply(band_frame_trans head x t bs root log buf Old).
intros a A;apply Frame;left.
destruct Seed as(_ & _ & BaseTab & Key).
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qz2c8c.

Module Qz2c8d.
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
Import Qz1cfc Qz2c8c Qz2c4f Qz224a Qz2617 Qz2212 Qz2249 Qz24e2 Qz2217 Qz181e Qz21ad Qz2ab3 Qz24d7 Qz24d3 Qz24d5 Qz22eb Qz182f Qz2585 Qz1f39 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz1828 Qz5 Qz12ab Qz1010 Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_delete_protected input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
head_orders msg tx s ->remaining_links s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Lower EndBuf Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good) ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(runtime_tables_heap_frame u w bs tx msg fence first owns (Pre owns Rt) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(emit_relocation_step input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv A C))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s u ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).

pose proof(lreach_reached _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(saved_emitter input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex Packet Log Header
(preserve_reservations_trans s u y _ _ _ _ _ Pre (preserve_reservations_frame u y _ _ _ _ _ eq_refl)) R). }
destruct(readable_destruct_deletion_input input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(deletion_call_protected s h x z ev rec tail bs tx msg fence first hp site args body ls rt v head region tab log buf
Seed Lower EndBuf Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call).
Qed.
End Qz2c8d.

Module Qz2c8e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz2616 Qz2619 Qz261a Qz2618 Qz261b Qz22eb Qz1f39 Qz8b7 Qz3 Qz1899 Qz44f Qz1a9 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz5 Qz1010 Qz1e.
Import Qz262f Qz1f3a Qz181e.
Import Qz2617.
Import Qz2634 Qz21ad.
Import Qz2637.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qz8b8 Qz2c81 Qz2c82 Qz2c83 Qz2c8a Qz2c8b Qz2c8d Qz2c76 Qz2c4f Qz2c66 Qz221f Qz2212 Qz2ab3 Qz8f2 Qz1765 Qzf0c Qzef6 Qz8b1 Qze97.
Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem destruct_protected input ctxt s0 k sys t lower root stack ev rec tail l a b head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
head_orders msg tx s ->remaining_links s tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
outer_seed head bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
let C:=band_state head bs tx msg fence first region tab log buf in C s ->C t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Seed Low High Above EndBuf C Initial.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
refine(simple2_band_dispatch 255 (or_intror(or_introl eq_refl)) main sys s t ev rec head bs tx msg fence first region tab log buf
(proj1 St) Site Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Seed (proj2 Order) EndBuf _ Run).
intros h y r Hit Eq Eval Good.
change(reached main sys opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1 St))).
enough(Done:Step y /\C y)by exact(proj2 Done).
refine(destruct_flow h y ev (fun u=>Step u /\C u) r lower (path_mapped _ _ _ _ M Hit) Ev Fr _ _ _ Eval Good End).
- intros x z Mx Move (Old & Bx);split.
+ exact(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+ exact(band_operand head x z bs tx msg fence first region tab log buf Seed (proj2 Order) EndBuf Move Bx).
- intros site f args x body ls rt v z Name At Here (Old & Bx) En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
split.
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(destruct_warm_layout s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(destruct_alive_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(destruct_getter_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(destruct_move_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_emit_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_deletion_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
}
assert(RM:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet (proj1(proj1 St)))
as(ws & item & items & Placed & Gap0 & Rows & Prefix).
destruct(Old ws item items Placed Gap0 Rows Prefix)as((_ & (_ & _ & _ & _ & _ & R & _) & _) & _);exact R. }
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct(destruct_warm_site h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh Bh At Here)as(Bal & _).
assert(W:message_warm_order x msg).
{ destruct(proj1(proj2(proj2 B)))as(_ & _ & (p & A & B0 & _) & L1 & L2).
destruct(proj1(proj2(proj2 Bal)))as(_ & _ & (q & A' & B' & _) & L1' & L2').
unfold message_warm_order;rewrite <-L1',<-L2',<-A',<-B',A,B0,L1,L2;exact(proj1 Orders). }
exact(destruct_warm_protected s bs pl rows n bo arr tx log buf msg fence first Before After head region tab h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call Low W Seed High EndBuf Bx).
+ exact(destruct_alive_protected input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia) EndBuf RM Mh Bh At Here En Call Bx).
+ exact(destruct_getter_protected input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia) EndBuf RM Mh Bh Eq Loc Order At Here En Call Bound Bx).
+ exact(destruct_move_protected input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old Packet Seed Low Above EndBuf Bx).
+ exact(destruct_emit_protected input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed (proj2 Order) EndBuf Initial Bx).
+ exact(destruct_delete_protected input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed (proj2 Order) EndBuf Bx).
- split;[|exact(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Sites.
End Qz2c8e.

Module Qz2c8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2366 Qz21bc Qz2193 Qz1c09 Qz21de Qz20c3 Qz21bf Qz2617 Qz2638 Qz181e Qz21ae Qz21ab Qz2593 Qz21ad Qz235a Qz2092 Qz1bf4 Qz2060 Qz205f Qz2228 Qz21a1 Qz24d7 Qz2587 Qz2515 Qz25f1 Qz2599 Qz2539 Qz25a7 Qz259b Qz25a4 Qz21e9 Qz259f Qz2557 Qz22e5 Qz259d Qz2555 Qz22d6 Qz255b Qz1f39 Qz21a8 Qz266e Qz246f Qz1f4d Qz8b7 Qzd4 Qz3 Qz450 Qz138d Qz3c9 Qz1893 Qz189e Qz189f Qz44f Qzd7b Qz1a9 Qz4a Qz1b3 Qz1b0 Qz8b1 Qz23 Qz1aac Qzd52 Qz133e Qz1aff Qz1b51 Qz18 Qz2c Qz136c Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import Qz31b Qz2c8e Qz2c4f Qz2ab3 Qz2c5f.
Import ListNotations.
Theorem band_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->outer_seed head bs tab ->88<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved Seed Low High Above EndBuf Initial.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc & Marks & _).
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
exact(destruct_protected s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak head region tab D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Fetch Call Seed Low High Above EndBuf Initial).
Qed.

Theorem band_without_destruct input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
88<=w2n bs ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Orders Good Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=255))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
exact(band_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After
(orders_memory msg tx x en eq_refl Orders)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed Low KeyGap LogBuf EndBuf Ia).
Qed.
End Qz2c8f.

Module Qz2c90.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2a43 Qz2231 Qz2a41 Qz235a Qz2243 Qz21bb Qz295d Qz2351 Qz222a Qz2229 Qz1f39 Qz2230 Qz8b7 Qz3 Qz1899 Qz188a Qz44f Qzde Qz8b1 Qz127b Qz1b4b Qz1b44 Qzd52 Qz3de Qz473 Qz1b4d Qz477 Qzf45 Qze0 Qz18 Qz186f Qz872 Qzdf7 Qz2ac Qz5d5 Qz15af Qzf57 Qz81 Qz8b8 Qz54 Qz55 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz86c Qz63 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz2c4f Qz2c66 Qz2c55 Qz2c4d Qz2ab3 Qz21c0.
Lemma band_refund {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
refund_path x y ->band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Path.
induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(band_operand head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Op).
- exact(band_stack stmt x y ev rec fuel r head bs tx msg fence first region tab log buf Seed Gap EndBuf Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
refine(band_low head x y bs tx msg fence first region tab log buf Seed Gap EndBuf D Bt _ Low).
intros k I;apply Keys;cbn in I;repeat destruct I as[<-|I];try discriminate;contradiction.
- intro R;exact(J(IH R)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma quiet_band_exit head region tab input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
outer_seed head bs tab ->w2n buf<=w2n tx ->
let W:=band_state head bs tx msg fence first region tab log buf in
(forall pre rr,evaluate(started_prefix(function_body f0),h)=(rr,pre) ->launch_flow rr ->
Live ev rec (ev+n2w 112)%w pre ->W pre) ->
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Outer EndBuf W Write Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->W pre ->rejection_tail pre t ev ->
W t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(band_refund head pre t bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1b4b.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(band_state_frame head mid t bs tx msg fence first region tab log buf (One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L (Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(proj1(Reject pre LiveP (Write pre None Run I LiveP) (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t /\driver_stack_placed t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP (Write t _ Early eq_refl LiveP)(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP (Write pre None Run I LiveP) (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End Qz2c90.

Module Qz2c91.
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
Import Qzd65 Qz1c09 Qz262a Qz2a41 Qz21ab Qz182f Qz1f39 Qz2151 Qz8b7 Qz1386 Qzd52 Qz1ba Qz1c74 Qz1321 Qz1390 Qze99 Qz5 Qz670 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2c4f Qz2c4d Qz2ab3 Qz4a Qz8f2.
Lemma world_launch_band (start origin x z:S) region tab hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall ws item,live_cache x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
outer_seed origin bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state origin bs tx msg fence first region tab log buf x ->
band_state origin bs tx msg fence first region tab log buf z.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (_ & _ & Bt & Tk) High EndBuf (Rx & Old).
pose proof(Keep ws item (proj1 Cache))as Mem.
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- refine(layout_reservations x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay T Al Span Bs Ts D B0 _ _ Rx).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros a A;rewrite Mem;[exact(Old a A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2c91.

Module Qz2c92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ef9 Qz1f0c Qz2617 Qz2618 Qz1862 Qz1f0e Qz8b7 Qz3 Qz17c Qz1 Qz1c21 Qz2ee Qz1a9 Qz480 Qzd52 Qz473 Qz1c1a Qz18 Qz2c Qz10 Qz15af Qze93 Qz81 Qz54 Qz55 Qz1576 Qz165f Qz1828 Qz5 Qzc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2c4f Qz2c55 Qz2ab3 Qz8f2.
Lemma launch_band_dispatch (s u:S) head region tab op bs tx log buf msg fence first:
let Q:=band_state head bs tx msg fence first region tab log buf in
mapped s ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u.
Proof.
intros Q M Seed Order EndBuf K Fetch Call Step.
destruct(source_work_total statement_steps frame_dispatch_call s)as(j & W).
pose proof(reached_dispatch_entry _ s s u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
destruct(frame_call_execution s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_return _ s _ z op rv C Cen Hop DL Run)|exact(call_handler_return4 _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(band_state_frame head t (set_locals (locals s) z) bs tx msg fence first region tab log buf Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(band_state_frame head t entry bs tx msg fence first region tab log buf Fin Layout)as InBand.
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(band_state_frame head last u bs tx msg fence first region tab log buf End).
refine(band_low head entry last bs tx msg fence first region tab log buf Seed Order EndBuf D B _ _ InBand).
+ intros key I;apply Keys;exact I.
+ intros q Bound;apply Words;lia.
Qed.
End Qz2c92.

Module Qz2c93.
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
Import alignment.
Import Parameters.
Import Qz236f Qz2358 Qz181e Qz2231 Qz2a41 Qz269b Qz20fa Qz21ab Qz2359 Qz2353 Qz1862 Qz223f Qz235f Qz269d Qz2a44 Qz2515 Qz2234 Qz2238 Qz23d8 Qz1f39 Qz236b Qz2a45 Qz26a7 Qz8b7 Qzd4 Qz3 Qz188a Qz44f Qz1a9 Qze50 Qz3d1 Qz8b1 Qz480 Qz1aac Qzd52 Qz133e Qz477 Qz18 Qz1da Qz2c Qz2ac Qz1b65 Qz5d5 Qz81 Qz8b8 Qz54 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz159 Qz4f.
Import Qz2a4d.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz127b Qz63 Qzf45 Qzdf7 Qzde Qz2c90 Qz2c91 Qz2c92 Qz2c4f Qz2ab3 Qz477 Qz86c.
Theorem quiet_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
outer_seed anchor bs tab ->w2n buf<=w2n tx ->
let I0:=band_state anchor bs tx msg fence first region tab log buf in
(forall h pre r ev rec,reached main sys(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->launch_flow r ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
storage_key_order bs tx ->I0 pre) ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (_ & Marks & _)
Layout SP (stop & Hstop & Al & Lim) Seed EndBuf I0 PrefixProof.
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_band_dispatch s t anchor region tab op bs tx log buf msg fence first
Ms Seed (proj2 Order) EndBuf ltac:(tauto) Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(quiet_band_exit s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys lower h y (opcode_decl op) r ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) Seed EndBuf _ _).
{ intros pre rr Prefix Fl _.
exact(PrefixProof h pre rr ev rec (reached_trans _ _ _ _ _ _ Site Hit) Eq Prefix Fl Buf Arena Ms Fr Sep
(proj1 X) (ex_intro _ aa(ex_intro _ ak L)) Order). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held (value & Result) ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(lookup_failure_impossible input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(reduce_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(reduce_price s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(quiet_setup_failure s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L)) h (opcode_decl op) pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
assert(Log:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X))))). }
pose proof(reached_message_site en mid ev rec (proj1 Men) Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (eq_sym(f_equal fst Data))
(upper_spill s pre ev rec tail root stack Chain N Up)))). }
pose proof(child_entry_at en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(quiet_launch_keys en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:heap_ptr_at mid stop).
{ change(heap_ptr_at(state_frame mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(child_heap_growth en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
refine(world_launch_band start anchor pre mid region tab top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al (conj Growth Lim) _ _ _ Before After _ LayoutPre Seed KeyGap EndBuf Held).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key Ikey;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key Ikey).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache) Live)as(-> & ->).
destruct Live as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(world_startup input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia) He HighTop a0 Above Below).
Qed.
End Qz2c93.

Module Qz2c94.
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
Import Qzd65 Qz184f Qz1837 Qz6aa Qz1787 Qzf7a Qz6a8 Qzd4 Qz3 Qz1 Qz1386 Qzed5 Qz18 Qzed2 Qzf7c Qzefe Qz11a9 Qz1829 Qze99 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qzf79 Qz6a5 Qzf83 Qz159 Qzc06 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.

Import Qz1d0a Qz2ab3 Qz4a Qz8f2.
Theorem warm_outer_peer {F}(s t:state 64 F)bs tx msg fence first r hp key value ret tab (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
outer_seed s bs tab ->gas_cell t tab 56=gas_cell s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M (h0 & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Row H Q ArgD Key Val Run (Outer & _ & Bt & Tk).
pose proof(heap_fold s hp h0 H Ptr)as E;subst h0.
destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(reusable_address_unique s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(reusable_set_segment s t hp r key value ret (proj1 Row) H Max M ArgD Key Val Run)as Keep.
destruct(List.Forall2_app_inv_l _ _ Block)as(prefix & tail & Pre & Last & Eold).
destruct(row_binding_member s bs block_rows prefix (Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & Eq0 & ((_ & Qs) & _)).
change(gas_cell s bs 32=Word(table_address q))in Qs.
assert(Addr:table_address q=tab)by congruence.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq0;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
assert(Seg:instance_segments q tab 88)by(left;auto).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str tab 88 Seg)as(Low & Size & End).
exact(Keep tab 88 (tab+n2w 56)%w Low Size End (proj1(apart_as_segments _ _)Peer tab 88 Seg)
ltac:(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)).
Qed.
End Qz2c94.

Module Qz2c95.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd65 Qz1c6 Qz21bc Qz1f0a Qz1f0d Qz222b Qz2235 Qz1c32 Qz1f17 Qz1d0a Qz8b7 Qzd4 Qz3 Qz1b0b Qzf6f Qz1 Qzf11 Qz1899 Qzd7b Qzde Qzd52 Qz18 Qzdf2 Qz1c4d Qz3d2 Qz54 Qzf01 Qz6f5 Qzf86 Qz679 Qzeff Qzf0d Qz5 Qzc08 Qzf79 Qz6a5 Qz149 Qzd3 Qz159 Qzebc Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.

Import ListNotations.

Import Qz1862 Qz1659.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz670 Qz2c4f Qz2c50 Qz2c94 Qz2ab3 Qz2c4e Qz2c4d Qz8f2 Qz1620 Qz4a.
Lemma launch_warm_band head region outer buf (s t:S) ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->mapped s ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
warm_relative_key s (load_table(memory s)ev 168) addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Fr M Setup RelKey Addr Run Seed Gap EndBuf (Rt & Old).
set(owns:=band_owns region bs buf)in *.
pose proof Setup as(_ & _ & (Ev & _) & _ & r & b & Tables & (floor & Rows) & (A & B)).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)
as(hp & H & Al & Lim & Pa & Pb & Wa & Wb & Row & _).
assert(S168:gas_cell s ev 168=Word(table_address r))by(rewrite Pa;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address r))by(rewrite Pa,A;apply load_cell_word).
destruct RelKey as(start & Start & Rel).
rewrite <-Pa in Rel;unfold heap_ptr_at in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & OrdEnd & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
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
assert(Ft:state_frame t=state_frame fin)by exact(eq_trans EndFrame Inner).
pose proof(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(warm_set_owned en fin bs tx msg fence first r hp addr (n2w 1) rv O BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first O eq_refl RO) (or_introl S152) RowEn H Rel eq_refl eq_refl eq_refl SetCall)
as(Post & Keep & _).
split.
- exact(runtime_table_restriction t bs tx msg fence first O owns(fun b len I=>or_introl I)
(owning_state_frame fin t bs tx msg fence first O Ft Post)).
- pose proof(band_outer head s bs outer log buf Seed Old)as Now.
assert(Se:outer_seed en bs outer)by exact Now.
pose proof(warm_outer_peer en fin bs tx msg fence first r hp addr (n2w 1) rv outer O BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first O eq_refl RO) (or_introl S152) RowEn H Rel eq_refl eq_refl eq_refl SetCall Se)as Root.
pose proof(band_end_exact buf EndBuf)as Exact.
apply(band_frame_trans head s t bs outer log buf Old).
intros q A0;rewrite(f_equal memory Ft:memory t=memory fin).
destruct A0 as[Inside|[-> | -> ]].
+ apply(Keep (block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)));[left;right;auto|].
unfold contained_word,receipt_region_size;lia.
+ apply(Keep bs 80 _ BsR);unfold contained_word;destruct Seed as(_ & _ & Bt & Tk).
rewrite frame_slot_offset by(pose proof(w2n_lt log);lia);lia.
+ exact Root.
Qed.
Import Qz2243 Qz2351 Qz2360 Qz2699 Qz1f39 Qz21a8 Qz8b7 Qz3 Qz1197 Qz188a Qz44f Qz23 Qzd52 Qz1300 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz173.
Import Qz1f22.
Import Qz2a49 Qz2a4a Qz1862 Qz2238 Qz63 Qzf45 Qzde Qz473.
Lemma launch_warm_call_band head region outer (x z:state 64 HostMemory.HostMemory) ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:
mapped x ->frame_record ev ->guest_arenas x ->executing_stack_state x ev rec ->
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region outer log buf x ->
band_state head bs tx msg fence first region outer log buf z.
Proof.
intros M Fr Ga Sx Root Enter Body Fl (addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
pose proof(setup_message bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
intros Seed Gap EndBuf Old.
exact(launch_warm_band head region outer buf en z ev rec addr rv bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Fr M Setup Rel Arg Body Seed Gap EndBuf (band_state_frame head x en bs tx msg fence first region outer log buf eq_refl Old)).
Qed.
End Qz2c95.

Module Qz2c96.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz222b Qz222c Qz2238 Qz26a1 Qz1f39 Qz165e Qz8b7 Qz3 Qzf98 Qzde Qz127b Qz1abc Qzd52 Qz473 Qz1aff Qz1f22 Qzf45 Qz18 Qz1b1e Qz31e Qz81 Qz5 Qz1e Qz173 Qz63.
Import Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz1862 Qz223e Qzddd Qz1c51 Qz670 Qz1 Qz188a.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2c4f Qz2c4d Qz2ab3 Qz4a Qz8f2 Qz2a46.
Lemma launch_fresh_band head region tab log buf (x t:S) bs tx msg fence first:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
fresh_step x t ->band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros (_ & _ & Bt & Tk) Gap EndBuf (hp & stop & Frame & _) (Rx & Old).
split;[exact(owning_heap_frame x t _ _ _ _ _ _ hp stop Rx Frame)|].
destruct Rx as(q & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
intros a A;rewrite Keep;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma launch_expand_band head region tab log buf (start x t:S) ev rec site args p ls rt r bs tx msg fence first:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
intros (_ & _ & Bt & Tk) Order EndBuf (Rx & Old).
split.
- exact(proj1(launch_expand_packet (fun _ _=>False) start x t ev rec site args _ ls rt _ bs tx msg fence first Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl _ Rx)).
- destruct Rx as(hp & _ & _ & _ & H & _ & Hi & _ & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
intros a A;rewrite Low;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2c96.

Module Qz2c97.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2c95 Qz2c96 Qz2c4f Qz2c90 Qz2ab3 Qz8f2 Qz2c66.
Import Qz21bf Qz28f4 Qz222d Qz235a Qz21c2 Qz2243 Qz2362 Qz21bb Qz223a Qz235c Qz223e Qz2363 Qz2351 Qz2360 Qz269e Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz28f8 Qz1f39 Qz21a8 Qz2237 Qz8b7 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qzde Qz2c8 Qz127b Qzd52 Qz1aff Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qze89 Qz12fe Qz2ac Qz31e Qz81 Qz54 Qz55 Qz1cc Qz5 Qz1e Qzf73 Qz173 Qz2072 Qz2070 Qz63 Qz68.
Import Qz1862 Qz2a43 Qz2a46 Qz2a4b Qz2a49.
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

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma quiet_prefix_protected head region tab start h pre f0 r ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Qz1e.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->
let Layout:=band_state head bs tx msg fence first region tab log buf in Layout s ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
Init Safe Price Outer BandGap B128 EndBuf Layout StartBand Lookup Seed.
assert(OrderBand:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(band_refund head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(launch_expand_band head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first (proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(quiet_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(remaining_warm_site opcode h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(setup_masked_argument opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(launch_warm_call_band head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga (proj1(proj2 Wa)) Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(started_prefix(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\Layout y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(band_operand head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(launch_fresh_band head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz2c97.

Module Qz2c98.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz2185 Qz2180 Qz1c32 Qz8b7 Qz3 Qz1 Qz1d00 Qz1d01 Qz44f Qz184e Qz23 Qzd52 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz1cfc Qz2186 Qz1f01 Qz3 Qz1 Qz44f Qz184e Qz4a Qzd52 Qzdf7 Qz1374 Qz5d5 Qze93 Qz81 Qz8b8 Qz5 Qz1e Qz8f2 Qz63 Qz4f.

Import Qz2c53 Qz2c60 Qz2c50 Qz2c4f Qz2ab3 Qz2c4d.
Import Qz1296 Qz1299 Qz2221 Qz1300.
Theorem lookup_code_band input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Visit)as At.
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
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(heap_account_read_frame true ex en tx target eq_refl A)(heap_block_read_frame ex en bs target eq_refl B)). }


destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Move:forall x y,state_frame y=state_frame x ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)
by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(account_band input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr
(proj1 Pre)(band_outer head en bs tab log buf Seed (proj2 Pre)) Gap LogBuf EndBuf)as(New & Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)
by exact(conj New(band_frame_trans head en z bs tab log buf (proj2 Pre) Frame)).
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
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
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(get_code_band en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf
RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf (Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.

Import Qz2243 Qz2351 Qz2360 Qz2699 Qz1f39 Qz21a8 Qz8b7 Qz3 Qz1197 Qz188a Qz44f Qz23 Qzd52 Qz1300 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz173.
Import Qz1f22.
Lemma launch_lookup_band head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key Seed B1 B2 Old.
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(lookup_code_band input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After Seed B1 B2
(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)
RM C Idx Order Addr Mode Run).
Qed.
End Qz2c98.

Module Qz2c99.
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
Import alignment.
Import Parameters.
Import Qz236f Qz2358 Qz181e Qz2231 Qz2a41 Qz269b Qz20fa Qz21ab Qz2359 Qz2353 Qz1862 Qz223f Qz235f Qz269d Qz2a44 Qz2515 Qz2234 Qz2238 Qz23d8 Qz1f39 Qz236b Qz2a45 Qz26a7 Qz8b7 Qzd4 Qz3 Qz188a Qz44f Qz1a9 Qze50 Qz3d1 Qz8b1 Qz480 Qz1aac Qzd52 Qz133e Qz477 Qz18 Qz1da Qz2c Qz2ac Qz1b65 Qz5d5 Qz81 Qz8b8 Qz54 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz159 Qz4f.
Import Qz2a4d.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz127b Qz63 Qzf45 Qzdf7 Qzde Qz2c90 Qz2c91 Qz2c92 Qz2c4f Qz2ab3 Qz477 Qz86c.
Import Qz2c93 Qz2c97 Qz2c98 Qz2360 Qz2243 Qz2363 Qz21bb.
Theorem quiet_band_closed anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
outer_seed anchor bs tab ->w2n buf<=w2n tx ->
let I0:=band_state anchor bs tx msg fence first region tab log buf in
128<=w2n buf ->w2n log<=w2n buf ->I0 s ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read
Layout SP EndHeap Seed EndBuf I0 B128 LogBuf Initial.
refine(quiet_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP EndHeap Seed EndBuf _).
intros h pre result ev rec Hit Eq Run Flow Buf Arena Mx Fr Gap St Init Order.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(proj1 Joint)as Ix.
pose proof(conj Ix(conj(proj2 Orders)(proj1(proj2 Read))))as Tables.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h (opcode_decl op) ev rec lower D Root Hit U P Time Floor Order Kind Eq Arena Fr St Init Ix)as Pricing.
refine(proj2(proj2(quiet_prefix_protected s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab start h pre (opcode_decl op) result ev rec Kind (reached_trans _ _ _ _ _ _ Root Hit) Eq Run Flow
Before After M Buf Arena Mx Fr Gap St Init Safe Pricing Seed KeyGap B128 EndBuf Initial _ Tables))).
intros site args x p ls rt v z StX Handles Here AtX Enter RunX Key. split.
- exact(record_lookup input ctxt s0 k sys lower h (opcode_decl op) site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Root Hit U P Time Floor Order Gap StX Handles Here AtX Enter RunX Key).
- exact(launch_lookup_band anchor region tab buf input ctxt s0 k sys lower h (opcode_decl op) site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Root Hit U P Time Floor Order Before KeyGap After Gap StX Handles Here AtX Enter RunX Key Seed LogBuf EndBuf).
Qed.
End Qz2c99.

Module Qz2c9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2366 Qz21bc Qz2193 Qz1c09 Qz21de Qz20c3 Qz21bf Qz2617 Qz2638 Qz181e Qz21ae Qz21ab Qz2593 Qz21ad Qz235a Qz2092 Qz1bf4 Qz2060 Qz205f Qz2228 Qz21a1 Qz24d7 Qz2587 Qz2515 Qz25f1 Qz2599 Qz2539 Qz25a7 Qz259b Qz25a4 Qz21e9 Qz259f Qz2557 Qz22e5 Qz259d Qz2555 Qz22d6 Qz255b Qz1f39 Qz21a8 Qz266e Qz246f Qz1f4d Qz8b7 Qzd4 Qz3 Qz450 Qz138d Qz3c9 Qz1893 Qz189e Qz189f Qz44f Qzd7b Qz1a9 Qz4a Qz1b3 Qz1b0 Qz8b1 Qz23 Qz1aac Qzd52 Qz133e Qz1aff Qz1b51 Qz18 Qz2c Qz136c Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import Qz31b Qz2c8e Qz2c4f Qz2ab3 Qz2c5f.
Import ListNotations.
Import Qz236f Qz2358 Qz181e Qz2231 Qz2a41 Qz269b Qz21ab Qz2359 Qz2353 Qz1862 Qz223f Qz235f Qz269d Qz2a44 Qz2515 Qz2234 Qz2238 Qz23d8 Qz1f39 Qz236b Qz2a45 Qz26a7 Qz8b7 Qzd4 Qz3 Qz188a Qz44f Qz1a9 Qze50 Qz3d1 Qz8b1 Qz480 Qz1aac Qzd52 Qz133e Qz477 Qz18 Qz1da Qz2c Qz2ac Qz1b65 Qz5d5 Qz81 Qz8b8 Qz54 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz159 Qz4f.
Import Qz2a4d.
Import Qz2c99 Qz20fa.
Import alignment.
Theorem band_without_quiet input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx x ->w2n sponge_frontier<=w2n pl ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
128<=w2n buf ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding (stop & H & Al & Lim) Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(path_clock_bound _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(quiet_band_closed head region tab (w2n op) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path (reached_trans _ _ _ _ _ _ At Site) Time _ Floor KeyGap Kind Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(orders_memory msg tx x en eq_refl Orders)
(readable_same bs tx msg fence first x en Eq Read)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
SP (ex_intro _ stop(conj _ (conj Al Lim))) Seed EndBuf Low ltac:(lia) Ia).
- destruct Funding as(cut & pre & A & B & C & L & E & Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
- change(heap_ptr_at(state_frame u)stop);rewrite <-End;exact H.
Qed.
End Qz2c9a.

Module Qz2c9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e51 Qz1f3e Qz229a Qz1f3f Qz182f Qz2680 Qz26b6 Qz225b Qz10d5 Qzd54 Qzd4 Qz3 Qz17c Qz450 Qz150a Qzde Qze50 Qz32a Qz8b1 Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz473 Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz3d2 Qz8eb Qz123e Qz3dc Qz1ec8 Qze1 Qz31e Qz1d56 Qz81 Qz11c8 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac.
Import Qz8b7 Qz262e Qz2618 Qz1f39 Qz2617.
Import Qz2c89 Qz21ad Qzf0d Qz2c4e Qz2c4d Qz2ab3 Qz158 Qz2c50.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys prologue en ->
storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
log_packet_head origin bs pl rows n bo arr tx log buf address anchor fence first lo ->
(exists e,active_child origin e) -> outer_seed en bs root ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning en bs tx anchor fence first(band_owns region bs buf) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
band_frame en t bs root log buf.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f3e.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f3f.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,separated_block_account_key block key \/created_key en block tx anchor fence first key ->
separated_block_account_key block key \/created_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(created_key_keep en m _ _ _ _ _ _ Preserve K)]. }

assert(Mem:memory m=memory en)by exact(f_equal fst Same).
assert(Seed:outer_seed m block root)by(unfold outer_seed,root_known_empty in *;unfold gas_cell in *;now rewrite Mem).
intros a InBand.
rewrite <- (f_equal (fun d=>d a) Mem : memory m a=memory en a).
refine(proj2(transfer_protected input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient root region
D Sys (reached_trans _ _ _ _ _ _ ProSite Move) Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0) Logs Act Seed BaseBS AboveBuf EndBuf (Preserve _ Rt)) a InBand).
apply(layout_move origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
Qed.
End Qz2c9b.

Module Qz2c9c.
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
Import Qz2373 Qz24c5 Qz21b6 Qz23e6 Qz2527 Qz182f Qz2680 Qz26b7 Qzd4 Qz3 Qzde Qz8b1 Qz23 Qz473 Qz18 Qz2ac Qz5d5 Qz3dc Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz170f Qze3 Qz5 Qz12ab Qz1e Qz86c.
Import Qz26be Qz1f39 Qz2617 Qz8b7.
Import Qz21ad Qzf0d Qz2c4e Qz2c4d Qz2ab3 Qz158 Qz2c50 Qz2c9b Qzd52.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma paid_move_band root region sys input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->
memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->readable_paid_keys pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word cm ->
reached(function_body guestFn_frame_start)entry prologue p ->state_frame p=state_frame entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,active_child origin e) -> outer_seed p bs root ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning p bs tx msg fence first(band_owns region bs buf) ->
forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
band_frame p t bs root log buf.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root) Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp & R & K & Links).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main (reached_trans _ _ _ _ _ _ At Pro)) Layout Old Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) Logs Act Outer BaseBS AboveBuf EndBuf Rt site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qz2c9c.

Module Qz2c9d.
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
Import Qz26ad Qz23e9 Qz2680.
Import Qz2618.



Import Qz1ba.
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz23e7 Qze68 Qz60d Qz197f Qz18bd Qz1b5b Qz8b3 Qz172f Qze1 Qz150a Qz123e Qze89 Qz1218 Qz479.
Import Qz23ea Qz1956 Qz616 Qz2f2 Qz319 Qz450 Qz455 Qz8eb Qzad2 Qz4f.
Import Qz26ab Qz26ba Qz23ec Qz26b9 Qz2617 Qz1f39 Qz1c09 Qz21ab Qzd52 Qz1675 Qz44f.
Import Qz23eb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.

Context (a:word 64).
Hypothesis Range:w2n bs<=w2n a /\ w2n a+8<=w2n tx.
Local Abbreviation Step:=(fun x:S=>memory x a=memory pre a).
Local Abbreviation Both:=(fun x:S=>Ready x /\Step x).
Lemma paid_dispatch_protected (Low:sourceBase<=w2n bs) input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->active_child p child ->frame_record child ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>Ready u /\Step u) site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr site args Here x b ls rt r y At (Init & Old) Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- transitivity(memory x a);[|exact Old].
exact(paid_dispatch_word input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim (proj1 Range) ltac:(lia) Run Flow).
Qed.
Lemma paid_emit_protected input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Ready x ->Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Old Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
transitivity(memory x a);[|exact Old].
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim ltac:(lia) _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(LogSpan:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma paid_protected_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- now rewrite (f_equal fst E:memory y=memory x).
Qed.

Lemma paid_prologue_protected input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
refine(checked_effects_sound prologue p Both paid_protected_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u args0 bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u args0 bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl (proj1 Prev))as TablesX.
split.
+ exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX Body).
+ exact(paid_emit_protected input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv D M
(reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX (proj2 Prev) Body).
Qed.
End Prologue.
End Qz2c9d.

Module Qz2c9e.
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
Import Qz1ef9 Qz1c09 Qz2373 Qz21ab Qz26ac Qz26ae Qz23e6 Qz26af Qz26b0 Qz2528 Qz2527 Qz2521 Qz26b8 Qz2520 Qz2680 Qz267a Qzd4 Qz3 Qz17c Qz172e Qz44f Qz4a Qze50 Qz8b1 Qz23 Qz3de Qz18 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz86c.
Import Qz26bb Qz26bc Qz26bd Qz26bf Qz26c0 Qz26b9 Qz1f39 Qz2617 Qz2618 Qz8b7 Qzd52 Qz159 Qz4f.
Import Qz2c9c Qz2c9d Qz2a5a Qz1862 Qz2c4f Qz18ac Qz3c9 Qzde Qz21ad Qz2c4e Qz2c4d Qz2ab3 Qz2c50 Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma paid_child_band head region tab sys input ctxt s0 k lower (en t:S) rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_layout_entry en t rec ->
memaddrs t=memaddrs en ->be t=be en ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,active_child origin e) -> outer_seed head bs tab ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
band_state head bs tx msg fence first region tab log buf pre ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows Opened Dt Bt Logs Act Outer BaseBS AboveBuf EndBuf KeyGap (Rt & Old).
split.
{ exact(proj1(launch_paid_child pre bs pl rows n bo arr tx log builder msg fence first (fun _ _=>False) input ctxt s0 k lower en t rec
D U P (reached_trans _ _ _ _ _ _ Sys Main) Data Dom Byte Time Low T J Rows Opened Dt Bt _ Rt)). }
destruct Opened as(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals).
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

pose proof(band_outer _ _ _ _ _ _ Outer Old)as SeedPre.
pose proof SeedPre as(_ & _ & Bt0 & Tk).
pose proof(proj1 T)as(h0 & _ & _ & _ & _ & _ & Lim0 & _ & TF & FM & Top & FH & _).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0 /\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:handler_outside child cr a0).
{ pose proof(proj2 Fr)as(Roof & _).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;
rewrite frame_slot_offset in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite (f_equal fst End:memory t=memory final).
transitivity(memory entry a0).
2:{ rewrite Older by lia;rewrite(f_equal fst Data:memory en=memory pre);exact(Old a0 Inside). }
refine(proj2(startup_protected_cell entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).

assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
assert(H:heap_ptr_at entry hp).
{ unfold heap_ptr_at;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(world_step origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte) _ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(PriorMem:forall a,protected_band bs tab log buf a ->memory p a=memory pre a).
{ intros a I;rewrite(f_equal memory E:memory p=memory entry),Older,(f_equal fst Data:memory en=memory pre);[reflexivity|].
destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
pose proof(paid_move_band pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first tab region sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Logs Act (band_outer _ _ _ _ _ _ SeedPre PriorMem)
BaseBS AboveBuf EndBuf (proj1(proj2 Seed) _ Rt))as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
transitivity(memory pre a0);[|symmetry;exact(PriorMem a0 Inside)].
refine(proj2(paid_prologue_protected pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed (PriorMem a0 Inside)) Body Flow TimeP _
(paid_dispatch_protected pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit A Fr))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
rewrite(Frame site x args body ls rt Seen Here Enter v y Call Good a0 Inside);exact(PriorMem a0 Inside).
Qed.
End Prologue.
End Qz2c9e.

Module Qz2c9f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz2377 Qz2c53 Qz2c83 Qz2c50 Qz2c54 Qz2c4f Qz21bf Qz229a Qz2ab3 Qz2244 Qz2243 Qz2362 Qz21bb Qz2c4d Qz2517 Qz2522 Qz22eb Qz2240 Qz2238 Qz1f39 Qz2151 Qz8b7 Qz1b56 Qz3 Qz1 Qz1197 Qz44f Qz4a Qzde Qzfc Qz8b1 Qz480 Qz23 Qzd52 Qz12bc Qz1aff Qzf45 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz173 Qz63 Qz4f.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem paid_account_band head region tab input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block s ws bs item (proj1 Cx) Placed)as(Low & End).
intros Seed KeyGap LogBuf EndBuf Old.
destruct(band_state_frame head x (set_locals ls(dec_clock x)) bs tx msg fence first region tab log buf eq_refl Old)as(Own0 & Pre).
pose proof(band_outer _ _ _ _ _ _ Seed Pre)as Sy.
destruct Names as[->| ->].
- destruct(readable_argument bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At (Sender eq_refl) Here Enter
(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.

pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
destruct(account_band input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr
Own0 Sy KeyGap LogBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head en z bs tab log buf Pre Post)).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_account_band input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr
Own0 Sy KeyGap LogBuf EndBuf)as(Rz & Post).
exact(conj Rz(band_frame_trans head en z bs tab log buf Pre Post)).
- assert(Addr:has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(funds_alive_operand op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga (proj1 Cell) Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}

destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(alive_protected input ctxt s0 k sys en z val lower bs pl rows n bo arr tx log buf msg fence first (ev+n2w 240)%w head region tab
D Sys Path U P Time Floor Before After Seed KeyGap LogBuf EndBuf (proj1(proj1 Ix)) (proj1 Ix) Addr KeyArg (conj Own0 Pre) Run).
Qed.
End Loss.
End Qz2c9f.

Module Qz2ca0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2c66 Qz2c96 Qz2c95 Qz2c98 Qz2c9f Qz2c90 Qz2c4f Qz21bf Qz223b Qz235a Qz2ab3 Qz21c2 Qz2243 Qz2362 Qz2374 Qz2387 Qz21bb Qz223a Qz235c Qz223e Qz2523 Qz22eb Qz2351 Qz2360 Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz1f39 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qz44f Qzde Qz2c8 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz1aff Qz477 Qz1bee Qzf21 Qzf45 Qz1300 Qz18 Qzdf7 Qze89 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qzf73 Qz173 Qz2070 Qz63 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma funds_lookup_band head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->
outer_seed head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intros Outer LogBuf EndBuf Old.
exact(lookup_code_band input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After Outer LogBuf EndBuf
(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)
RM C Idx Order Addr Mode Run).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma paid_prefix_protected head region tab input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
outer_seed head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand.
pose proof(proj2 Order)as OrderBand.
pose proof KeyGap as BandGap.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.

set(LayoutAt:=band_state head bs tx msg fence first region tab log buf).
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(band_refund head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(paid_record_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(launch_expand_band head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first (proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(before_mark funds_mark(function_body f0))h q y ->
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
split.
+ exact(proj1(funds_record_lookup input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+ intros Ry;exact(funds_lookup_band head region tab buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key Outer LogBuf EndBuf Ry). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
exact(paid_account_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Outer KeyGap LogBuf EndBuf Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(funds_other_warm op h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(funds_masked_argument op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(launch_warm_call_band head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga (proj1(proj2 Wa)) Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(band_operand head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(launch_fresh_band head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz2ca0.

Module Qz2ca1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2ca0 Qz2c90 Qz2c4f Qz21bf Qz23cc Qz23ce Qz2231 Qz235a Qz2ab3 Qz1f3c Qz2243 Qz2a1a Qz21bb Qz22eb Qz2351 Qz222a Qz1f39 Qz2230 Qz8b7 Qz1b56 Qz3 Qz1899 Qz188a Qz44f Qzde Qzfc Qz8b1 Qz480 Qz127b Qz1b44 Qzd52 Qz473 Qz477 Qzf45 Qze0 Qz18 Qzdf7 Qz5d5 Qz15af Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz86c Qz63 Qz68.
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

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma paid_band_exit head region tab input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=241 \/op=242) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
outer_seed head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
let W:=band_state head bs tx msg fence first region tab log buf in
W s ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Outer B128 LogBuf EndBuf W StartBand Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(paid_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->W pre).
{ intros pre result Run Fl.
exact(proj2(proj2(paid_prefix_protected s bs pl rows n bo arr tx log buf address msg fence first lo
head region tab input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand))). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->W pre ->rejection_tail pre t ev ->
W t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(band_refund head pre t bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Path L)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L).
destruct(Reject t LiveP (Write t _ Early eq_refl)(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP (Write pre None Run I) Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
pose proof(reached_return_time _ _ _ _ A)as T.
destruct(evaluate(begin_generic,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(funds_success f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(band_state_frame head mid t bs tx msg fence first region tab log buf Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L (Write pre None Run I))).
Qed.
End Loss.
End Qz2ca1.

Module Qz2ca2.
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
Import Qz1c13 Qz236f Qz20b0 Qz2980 Qz1f31 Qz1f38 Qz181e Qz2231 Qz2981 Qz2353 Qz20f8 Qz2395 Qz20f7 Qz2393 Qz2243 Qz2362 Qz2a4f Qz21bb Qz2392 Qz2517 Qz251e Qz2515 Qz26c2 Qz2522 Qz2234 Qz1f1e Qz236b Qz1f3a Qz2151 Qz188a Qz184e Qz1a9 Qz3d1 Qz480 Qz1aac Qz133e Qz477 Qzf45 Qz1da Qz2c Qz8f2 Qz63.
Import Qz21ad.
Import Qz26c1.
Import Qz20fa Qz269b.
Import Qz1ef9 Qz1c09 Qz2373 Qz21ab Qz26ac Qz26ae Qz23e6 Qz26af Qz26b0 Qz2528 Qz2527 Qz2521 Qz26b8 Qz2520 Qz2680 Qz267a Qzd4 Qz3 Qz17c Qz172e Qz44f Qz4a Qze50 Qz8b1 Qz23 Qz3de Qz18 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz86c.
Import Qz26bb Qz26bc Qz26bd Qz26bf Qz26c0 Qz26b9 Qz1f39 Qz2617 Qz2618 Qz8b7 Qzd52 Qz159 Qz4f.
Import Qz2a55 Qz2a41 Qz1862.
Import Qz2a5a.
Import Qz2c9e Qz2ca1 Qz2c4f Qz2ab3 Qz2c92 Qz2a54.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=241 \/op=242) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
outer_seed anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf s ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (Target0 & Marks & _)
Layout Good SP Outer BaseBS B128 AboveBuf EndBuf StartBand.
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_band_dispatch s t anchor region tab op bs tx log buf msg fence first
Ms Outer (proj2 Order) EndBuf ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(paid_band_exit s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X) Layout Init Seed Target Outer B128 ltac:(lia) EndBuf StartBand _).
intros pre u en mid value Exec (target & PaidPath) Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact E).
assert(Flow:launch_flow (@None (result 64)))by exact Logic.I.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(no_paid_alive s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(readable_sender s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(paid_accounts_only s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(reduce_paid_price s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ AtEn))as Clock.
assert(Aen:guest_arenas en).
{ refine(generic_arenas input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:memory_globals en=memory_globals pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(executing_stack_data pre en ev rec Same Stack)as St.
pose proof(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X)))))as Log.

assert(PreChain:current_chain pre ev rec tail).
{ exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill s pre ev rec tail root stack Chain N Up))). }
pose proof LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions (proj1 IxPre) OrderPre MarkPre)as(Tables & Journal).
pose proof(located_readable_current_key s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High) Pres)as Input.
assert(Rows:readable_launch_rows en).
{ refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(readable_input_rows h pre u ev (opcode_decl op) target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(readable_paid_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(paid_keys_from_path h pre u en ev (opcode_decl op) target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(paid_layout_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(cache_slot_below_block pre ws bs item PreCache Placed)as(Bottom & Ceiling).
pose proof(live_cache_same pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & BaseWs & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by lia.
refine(paid_child_band pre bs pl rows n bo arr tx log s buf address lo kb msg fence first anchor region tab sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP Layout _ Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt Good (ex_intro _ ev E) Outer BaseBS AboveBuf EndBuf KeyGap Held).
destruct(paid_packet s bs pl rows n bo arr tx log buf address msg fence first lo
(fun _ _=>False) input ctxt s0 k sys lower h pre op None ev rec kb D Root Hit U P Time Floor Order KeyGap Op H Exec Flow Before After Buf Arena Fr Sep (proj1 X) Layout Init Safe Seed Target)
as(((_ & ((Data1 & _) & _)) & _) & _ & _).
intros ws0 item0 L0 _ _ Rows0 Cache;exact(conj(proj1 Data1 L0 Rows0)(proj2 Data1 ws0 item0 kb Cache)).
Qed.
End Qz2ca2.

Module Qz2ca3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2366 Qz21bc Qz2193 Qz1c09 Qz21de Qz20c3 Qz21bf Qz2617 Qz2638 Qz181e Qz21ae Qz21ab Qz2593 Qz21ad Qz235a Qz2092 Qz1bf4 Qz2060 Qz205f Qz2228 Qz21a1 Qz24d7 Qz2587 Qz2515 Qz25f1 Qz2599 Qz2539 Qz25a7 Qz259b Qz25a4 Qz21e9 Qz259f Qz2557 Qz22e5 Qz259d Qz2555 Qz22d6 Qz255b Qz1f39 Qz21a8 Qz266e Qz246f Qz1f4d Qz8b7 Qzd4 Qz3 Qz450 Qz138d Qz3c9 Qz1893 Qz189e Qz189f Qz44f Qzd7b Qz1a9 Qz4a Qz1b3 Qz1b0 Qz8b1 Qz23 Qz1aac Qzd52 Qz133e Qz1aff Qz1b51 Qz18 Qz2c Qz136c Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import Qz31b Qz2c8e Qz2c4f Qz2ab3 Qz2c5f.
Import ListNotations.
Import Qz236f Qz2358 Qz181e Qz2231 Qz2a41 Qz269b Qz21ab Qz2359 Qz2353 Qz1862 Qz223f Qz235f Qz269d Qz2a44 Qz2515 Qz2234 Qz2238 Qz23d8 Qz1f39 Qz236b Qz2a45 Qz26a7 Qz8b7 Qzd4 Qz3 Qz188a Qz44f Qz1a9 Qze50 Qz3d1 Qz8b1 Qz480 Qz1aac Qzd52 Qz133e Qz477 Qz18 Qz1da Qz2c Qz2ac Qz1b65 Qz5d5 Qz81 Qz8b8 Qz54 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz159 Qz4f.
Import Qz2a4d.
Import Qz2c99 Qz20fa.
Import alignment.
Import Qz2ca2 Qz21ae Qz21ad.
Theorem band_without_paid input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx x ->w2n sponge_frontier<=w2n pl ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
128<=w2n buf ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_pending [241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(path_clock_bound _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(paid_dispatch_band head region tab (w2n op) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path (reached_trans _ _ _ _ _ _ At Site) Time _ Floor KeyGap Kind Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(orders_memory msg tx x en eq_refl Orders)
(readable_same bs tx msg fence first x en Eq Read)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut & pre & A & B & C & L & E & Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End Qz2ca3.

Module Qz2ca4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bf Qz2375 Qz229a Qz2244 Qz2243 Qz2362 Qz21bb Qz2518 Qz2517 Qz22eb Qz2685 Qz2680 Qz222b Qz2238 Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz1197 Qz44f Qzde Qz23 Qzd52 Qz12bc Qz1c1d Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz11c8 Qz54 Qze3 Qz5 Qz1e Qz173.
Import Qz2a47 Qz2a51 Qz1862.
Import Qz2c4f Qz2ab3 Qz2c90 Qz8f2.
Import Qz2c54 Qz2c53 Qz2c50 Qz2c4d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem create_account_band head region tab ws input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work Outer KeyGap LogBuf EndBuf Prior.
assert(Key:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\readable_key bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(readable_create_argument h x ev bs tx msg fence first site args p ls rt Mh (proj1(proj1(proj1 Cell))) At Here Enter _ _).
2:{ unfold gas_cell;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Prior)as(Rg & Old).
pose proof(band_outer _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state en bs tx msg fence first region tab log buf z)
by exact(conj(proj1 Held)(band_frame_trans _ _ _ _ _ _ _ Old (proj2 Held))).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(account_band input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_account_band input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End Qz2ca4.

Module Qz2ca5.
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
Import Qz21bf Qz262a Qz23b7 Qz23b0 Qz20f7 Qz21c2 Qz2243 Qz21bb Qz23b1 Qz2389 Qz2351 Qz2238 Qz1f39 Qz8b7 Qz1386 Qz44f Qzde Qz127b Qzd52 Qz18 Qz5 Qz63 Qz4f.
Import Qz240a Qz1862 Qz670 Qz159.
Import Qz2c4f Qz2ab3 Qz2c90 Qz8f2.
Import Qz2c4d Qz4a.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Local Abbreviation Has:=(fun x=>band_state head bs tx msg fence first region tab log buf x).

Theorem creation_buffers_band h early second:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
mapped h ->output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
pair_rule (creation_cut early second) h (fun x=>
((copy_watch s x bs tx msg fence first ev rec watch /\
Has x /\setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
paid_tables bs pl rows n bo arr tx log buf msg fence first x /\target_cells s x ev msg) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words s x rec).
Proof.
intros Seed KeyGap EndBuf M Steps;apply(pair_from_output _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit (((W & Lx & Rest) & Bg) & Rx) H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp (heap_next hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill (cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound. }
destruct(fresh_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
pose proof(proj1(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out (proj1 I)))as Res.
destruct Lx as(R & Old);split;[exact(Res _ R)|].
destruct R as(hp0 & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(heap_fold x hp hp0 H Ptr)as Eq;subst hp0.
pose proof Seed as(_ & _ & G1 & G2).
intros q Iq.
assert(Range:w2n bs<=w2n q /\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(lia) ltac:(lia));exact(Old q Iq).
Qed.
End Prefix.
End Qz2ca5.

Module Qz2ca6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23b8 Qz21bf Qz23be Qz26c4 Qz23bd Qz2375 Qz290e Qz23bf Qz23b7 Qz21ab Qz20f7 Qz21c2 Qz2243 Qz21bb Qz2389 Qz2518 Qz22eb Qz2351 Qz2360 Qz269e Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz28f8 Qz1f39 Qz21a8 Qz2151 Qz8b7 Qzd4 Qz3 Qz17c Qz1197 Qz450 Qz3c9 Qz188a Qz44f Qz1a9 Qzde Qz127b Qz23 Qzd52 Qz1aff Qz1be1 Qz41a Qz1c1d Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qzdf7 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qze3 Qz44e Qz5 Qz1e Qz63.
Import Qz2a5c Qz2a5d Qz2a43 Qz2a46 Qz1862.
Import Qz2c4f Qz2ab3 Qz2c90 Qz8f2.
Import Qz2ca4 Qz2ca5 Qz2c96.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_band_prefix head region tab input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz2389.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
Live ev rec watch pre /\record_words s pre rec /\
band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target Outer KeyGap LogBuf EndBuf Prior.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Out:output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(address_frames_suffice s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor create_address_frame create2_address_frame).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start d frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity) At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(reached_keeps_key _ _ Cs frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(reached_keeps_key _ _ Cp frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as B.
unfold keccak_scratch_layout;rewrite A,B;exact Scratch.
}
pose proof(creation_buffers_band s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls))) Fr Gap Floor Before After start kb Layout head region tab h early second Outer KeyGap EndBuf Mh Out)as Pair.
set(LayoutAt:=fun x=>band_state head bs tx msg fence first region tab log buf x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

set(a:=watch)in *.
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(band_refund head x z bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(checked_pair_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre (reached_root _ _) _ Run Flow).
2:{
split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H Prior)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\calls_here q f args).
{ destruct early;[exact(reached_cut_call ca_mark _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(account_message s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0) Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(readable_create_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
pose proof Layout as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(cache_slot_below_block s ws bs item (proj1 Cx) Placed)as(Low & End).
exact(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work Outer KeyGap LogBuf EndBuf Lx0). }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(launch_expand_band head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first (proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Outer (proj2 Order) EndBuf Lx0). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End Qz2ca6.

Module Qz2ca7.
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
Import Qz2373 Qz229a Qz2458 Qz2617 Qz2618 Qz24c5 Qz26c0 Qz26bd Qz23e6 Qz26bc Qz22eb Qz182f Qz1f39 Qz26be Qz8b7 Qzd4 Qz3 Qz60f Qz1218 Qz150a Qz172e Qz44f Qz4a Qz8b1 Qz23 Qzd52 Qz3de Qz18 Qz186f Qz2ac Qz5d5 Qz1ec9 Qze1 Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e.
Import Qz2c9b Qz2c9d Qz21ad Qz2ab3 Qz2c4e Qzf0d Qz2c50 Qz2c4d Qz18ac Qz3c9 Qzde Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma creation_child_band region tab sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,active_child origin e) -> outer_seed pre bs tab ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
runtime_tables_owning pre bs tx msg fence first (band_owns region bs buf) ->
band_frame pre entry bs tab log buf -> band_frame pre final bs tab log buf.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Logs Current SeedPre BaseBS AboveBuf EndBuf KeyGap Rt0 OpenKeep.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
pose proof SeedPre as(_ & _ & Bt0 & Tk).
pose proof(proj1(proj1 Init))as(h0 & _ & _ & _ & _ & _ & Lim0 & _ & TF & FM & Top & FH & _).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0 /\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:handler_outside child cr a0).
{ pose proof(proj2 Fr)as(Roof & _).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;
rewrite frame_slot_offset in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
transitivity(memory entry a0).
2:exact(OpenKeep a0 Inside).
refine(proj2(startup_protected_cell entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(created_key_keep entry p _ _ _ _ _ _ (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
assert(Old:band_frame pre p bs tab log buf).
{ intros q I;rewrite(f_equal memory E:memory p=memory entry);exact(OpenKeep q I). }
pose proof(transfer_switch_band tab region origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Layout Initial Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key) Logs Current
(band_outer _ _ _ _ _ _ SeedPre Old) BaseBS AboveBuf EndBuf (proj1(proj2 Seed) _ Rt0))as KeepLayout.
transitivity(memory pre a0);[|symmetry;exact(Old a0 Inside)].
refine(proj2(paid_prologue_protected pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed (Old a0 Inside)) Body Flow Cut _
(paid_dispatch_protected pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit Act Fr))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1218.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:{ rewrite(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good a0 Inside);exact(Old a0 Inside). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz2ca7.

Module Qz2ca8.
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
Import Parameters SourceSemantics.
Import extra.
Import Qz2373 Qz26cd Qz26ce Qz2450 Qz2989 Qz2451 Qz2452 Qz244f Qz2618 Qz21ab Qz21ad Qz20f7 Qz26ba Qz2534 Qz182f Qz2680 Qz26b9 Qz2151 Qz17c Qzdbc Qz15af Qz54 Qz159 Qz63.
Import Qz229a Qz242d Qz245d Qz2977 Qz26cf Qz2988 Qz243f Qz2447 Qz2663 Qz2617 Qz24c5 Qz2353 Qz22eb Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz3d1 Qz1c23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qzf5e Qz81 Qz8b8 Qz55 Qze3 Qz1828 Qz5 Qz1cf9 Qz12ab Qz1e Qz8f2 Qz1c7.
Import Qz2a63 Qz220e Qz670.
Import Qz298a.
Import Qz2ca7 Qz2c4f Qz2c50 Qz2ab3 Qz2c4d Qz2a64.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_protected (head:S) (region:word 64->N->Prop) (tab:word 64) (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
band_state head bs tx msg fence first region tab log buf z ->
band_state head bs tx msg fence first region tab log buf last.

Theorem creation_launch_band head region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->
outer_seed head bs tab ->88<=w2n bs ->
w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
creation_launch_protected head region tab boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good Placed Outer BaseBS AboveBuf EndBuf KeyGap.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_protected.
pose proof(creation_launch_writes input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Dispatch Clock Floor Front Before After Layout Good Placed)as Rel.
intros a z last ev rec ca sender sp m v Data (X & Old).
split;[exact(proj1(proj2(Rel a z last ev rec ca sender sp m v Data) _ X))|].
destruct Placed as(parent & pr & _ & _ & _ & E0 & _).
destruct Data as(Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & BT0x & TF0 & FM0 & Top0 & FH0 & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
assert(Mem:band_frame z entry bs tab log buf).
{ pose proof Outer as(_ & _ & BT0 & TK).
intros q I;apply Lower.
destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log s buf address lo kb msg fence first region tab sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke Good (ex_intro _ parent E0)
(band_outer _ _ _ _ _ _ Outer Old) BaseBS AboveBuf EndBuf KeyGap X Mem)as Final.
intros q I;rewrite(f_equal fst End:memory last=memory final), (Final q I);exact(Old q I).
Qed.
End Qz2ca8.

Module Qz2ca9.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz8c3 Qz1c6 Qz229a Qz182f Qz242f Qzd4 Qz3 Qz1 Qz18 Qz54 Qz55 Qz670 Qz12ab Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz8f.
Import Qz2c62 Qz221d Qz129f.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem created_mark_older {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
created_key s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply return_zero_state in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(heap_ptr_at s hp)in Ptr.
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:table_address stored=table_address row)
by(pose proof(proj2 Slot)as Stored;change(gas_cell s tx 56=Word(table_address stored))in Stored;
change(gas_cell s tx 56=Word(table_address row))in Cell;congruence).
rewrite Val in Slot.
destruct(returning_mark_read s mid 56 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
intros Base.
pose proof(proj1(proj2(proj2 Ready)) created_row _ Member Cell)as Bound.
refine(warm_event_older s mid hp row addr bs tx Map Ptr Hi Live Base ltac:(lia) ltac:(lia) ltac:(lia) _).
right;exists en,fin,value;exact(conj Entry(conj Exit(conj T(conj K(conj V Body))))).
Qed.
End Qz2ca9.

Module Qz2caa.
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
Import Parameters SourceSemantics.
Import extra.
Import Qz1f0d Qz1c13 Qz229a Qz2434 Qz265c Qz262a Qz23b0 Qz2424 Qz220e Qz182f Qz2685 Qz2680 Qz1c32 Qz1f1e Qz26b4 Qz8b7 Qz3 Qz1 Qz44f Qz184e Qz1a9 Qz23 Qz12a0 Qz1aad Qzd52 Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz159.
Import Qz2c54 Qz2c88 Qz2c50 Qz2c4e Qzf0d Qz2c4d Qz2ab3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).

Theorem created_nonce_protected tab region input ctxt initial k sys d (s t:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
outer_seed s bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning s bs tx msg fence first(band_owns region bs buf) ->
band_frame s t bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(reached_return_time _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\preserves_reservations s z bs tx msg fence first /\Rows z /\Cache z).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(preserve_reservations_frame s g bs tx msg fence first E)as Pass.
pose proof(created_key_keep s g _ _ _ _ _ _ Pass Key)as K.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(creation_account_layout input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Sub At) U P Clock Floor Before After Work Arg (proj1(proj2 Tg)) K
(rows_frame_step s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(cache_frame_eq s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs) Get). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Rz & Cz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:preserves_reservations s u bs tx msg fence first)by
(intros X H;exact(proj1(relocation_heap z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor (proj1 Work) Before After Rz Cz)as(Ru & Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(initialized_dispatch_storage_key input ctxt initial k d _ u D Sd (reached_trans _ _ _ _ _ _ Path At))as(base & BG & K).
pose proof(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
rewrite B in BG;injection BG as <-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof Ru as(prior & (rn & _ & _ & (ptr & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof New as(R & Index & Ord1 & All).
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Key)as Kg.
destruct(created_key_reads g bs tx msg fence first ca Kg (proj1(proj2 Tg)))as(Tk & Bk).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
assert(Mem:memory g=memory s)by exact(f_equal memory E).
destruct(resident_account_band input ctxt initial k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Visit) U P Get ltac:(lia) (proj1 Tg) Floor ca Tk Bk Arg
(preserve_reservations_frame s g _ _ _ _ _ E _ Rt)
(band_outer s g bs tab log buf Outer ltac:(intros q Iq;now rewrite Mem)) High ltac:(lia) EndBuf)as(_ & Band).
destruct Live as(p & _ & _ & _ & Hp & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold heap_ptr_at in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
assert(Init:band_frame s u bs tab log buf).
{ intros a InBand.
pose proof Outer as(_ & _ & G1 & G2).
assert(Bounds:w2n bs<=w2n a /\w2n a+8<=w2n tx).
{ destruct InBand as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia) ltac:(lia)),(Band a InBand),Mem;reflexivity. }
pose proof(commit_protected bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb tab
M0 (reached_trans _ _ _ _ _ _ Site At) Base Span Gap Order High After New K Ru Cu A
(or_intror(created_key_keep s u _ _ _ _ _ _ Pass Key)) Body (band_outer _ _ _ _ _ _ Outer Init)
ltac:(lia) AboveBuf EndBuf)as Last.
intros q Iq;rewrite(f_equal memory End:memory t=memory last),(Last q Iq);exact(Init q Iq).
Qed.
End Qz2caa.

Module Qz2cab.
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
Import Parameters SourceSemantics.
Import extra.
Import Qz1f0d Qz1c13 Qz26d0 Qz229a Qz2629 Qz265b Qz2437 Qz26d1 Qz265d Qz2447 Qz2534 Qz2449 Qz2680 Qz1c32 Qz1f1e Qz1f39 Qz26b2 Qz8b7 Qz3 Qz44f Qz184e Qz1a9 Qz23 Qz1aad Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2.
Import Qz182f Qz2ca9 Qz2caa Qz2c88 Qz2c50 Qz2c4e Qzf0d Qz2c4d Qz2ab3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_storage_protected tab region input ctxt initial k sys d (s z:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
outer_seed s bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning s bs tx msg fence first(band_owns region bs buf) ->
band_frame s z bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & (Mark & Arg & rv & Mk) & E & (Inc & Addr & ri & Run) & F) Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,state_frame y=state_frame x ->Rows x ->Cache x ->Rows y /\Cache y).
{ intros x y Eq R C;exact(conj(rows_frame_step x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(cache_frame_eq x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra & Ca).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta & Ka).
destruct(initialized_dispatch_storage_key input ctxt initial k d _ a D Sd Da)as(base & BG & K).
pose proof(proj1 Ta)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in BG;injection BG as <-.
destruct(clear_layout bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb & Cb).
destruct(creation_destroy input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb & Kb & Transfer & _).
destruct(Frame b c B Rb Cb)as(Rc & Cc).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(mark_created_layout c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv & Cv).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv & Pass & _).
destruct(Frame v e E Rv Cv)as(Re & Ce).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v e ca E Tv
(created_key_keep c v _ _ _ _ _ _ Pass Kc))as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
pose proof(clear_protected bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb tab
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done
(band_outer s a bs tab log buf Outer ltac:(intros q I;now rewrite(f_equal memory A:memory a=memory s))) ltac:(lia) AboveBuf EndBuf)as Clear.
pose proof(created_mark_older c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk ltac:(lia))as Marked.
assert(Init:band_frame s e bs tab log buf).
{ intros q I.
pose proof Outer as(_ & _ & G1 & G2).
assert(Bounds:w2n bs<=w2n q /\w2n q+8<=w2n tx).
{ destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
rewrite(f_equal memory E:memory e=memory v),(Marked q (proj1 Bounds)(proj2 Bounds)),
(f_equal memory B:memory c=memory b),(Clear q I),(f_equal memory A:memory a=memory s);reflexivity. }
pose proof(created_nonce_protected tab region input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock (path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De)) Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run
(band_outer _ _ _ _ _ _ Outer Init) AboveBuf EndBuf
(preserve_reservations_frame v e _ _ _ _ _ E _ (Pass _ (preserve_reservations_frame b c _ _ _ _ _ B _
(proj1(proj2 Transfer _ (preserve_reservations_frame s a _ _ _ _ _ A _ Rt)))))))as Nonce.
intros q I;rewrite(f_equal memory F:memory z=memory f),(Nonce q I);exact(Init q I).
Qed.
End Qz2cab.

Module Qz2cac.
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
Import Parameters SourceSemantics.
Import extra.
Import Qz1f0d Qz1f0c Qz1c13 Qz229a Qz2447 Qz26d2 Qz2617 Qz1f38 Qz21ab Qz20f7 Qz1c32 Qz1f1e Qz1f39 Qz21a8 Qz2151 Qz8b7 Qz3 Qz44f Qz184e Qz1a9 Qze50 Qzd52 Qzdf7 Qz5d5 Qz81 Qz54 Qz5 Qz12ab Qz1e Qz8f2 Qz159 Qz1c7.
Import Qz2cab Qz2c50 Qz2c4e Qzf0d Qz2c4d Qz2ab3 Qz4a Qz1828.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem guard_storage_band tab region input ctxt initial k sys d (s a en z t:S) ca lower kb m (fp:word 64) root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)en ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->state_frame t=state_frame z ->
storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
outer_seed a bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
runtime_tables_owning a bs tx msg fence first(band_owns region bs buf) ->
band_frame a t bs tab log buf.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws & item & L & Work & PW & Placed & LL & C & Gap & Rows).
pose proof Rows as Ra;pose proof C as Ca.
destruct(cache_slot_below_block a ws bs item(proj1 Ca)Placed)as(Base & Span).
assert(Initial:band_frame a en bs tab log buf).
{ pose proof Outer as(_ & _ & G1 & G2).
pose proof Rt as(h0 & _ & _ & _ & _ & _ & Lim0 & BT & TF & FM & MF & FH & _).
change(w2n h0<=scratchStart)in Lim0.
intros q I;apply Outside.
destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
pose proof(reached_domain _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(trace_storage_protected tab region input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace (band_outer _ _ _ _ _ _ Outer Initial) AboveBuf EndBuf
(runtime_tables_heap_frame a en _ _ _ _ _ _ Rt Dom Byte _ _))as Result.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;lia.
- intros q I;rewrite(f_equal memory End:memory t=memory z),(Result q I);exact(Initial q I).
Qed.
End Qz2cac.

Module Qz2cad.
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
Import Parameters SourceSemantics.
Import extra.
Import Qz242d Qz245d Qz2977 Qz26cf Qz2988 Qz243f Qz2447 Qz2663 Qz24c5 Qz21a8 Qz2c5 Qze50 Qz1c23 Qzf5e Qz8b8 Qz55 Qz1828 Qz1cf9 Qz1c7.
Import Qz2a62 Qz2a64 Qz220e Qz2618 Qz670.
Import Qz2426 Qz26c6 Qz297d Qz23f3 Qz241f Qz2376 Qz2982 Qz23f8 Qz229a Qz2979 Qz297a Qz2438 Qz2983 Qz26c7 Qz2984 Qz2428 Qz2978 Qz297c Qz2617 Qz2353 Qz2421 Qz2987 Qz2530 Qz22eb Qz269e Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz450 Qz188f Qz188a Qz1386 Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qz3d1 Qz8b1 Qz480 Qzd52 Qz473 Qz1be1 Qz41a Qz477 Qz18 Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz15af Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz3ca.
Import Qz2ca8 Qz2cac Qz2c4f Qz2c50 Qz2c4d Qz2ab3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_open_band (head:S) (region:word 64->N->Prop) (tab:word 64) (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
band_state head bs tx msg fence first region tab log buf after ->
band_state head bs tx msg fence first region tab log buf y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem launch_open_band head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
creation_launch_protected head region tab start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_band head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Next. unfold creation_open_band.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step (Rt & Old).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
assert(Rel:relocation_step a z bs tx msg fence first).
{ refine(relocation_trans a en z _ _ _ _ _ _
(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(runtime_tables_heap_frame a en bs tx msg fence first X R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
+ intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr0 len I)as(_ & _ & Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold contained_word in C0;lia. }
pose proof(guard_storage_band tab region input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step
(band_outer _ _ _ _ _ _ Outer Old) AboveBuf EndBuf Rt)as TraceBand.
assert(AtZ:band_state head bs tx msg fence first region tab log buf z)
by exact(conj(proj1(Rel _ Rt))(band_frame_trans _ _ _ _ _ _ _ Old TraceBand)).
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(band_state_frame head z y bs tx msg fence first region tab log buf E AtZ)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(executing_stack_data z y ev rec (f_equal (@memory_globals _) E) Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(band_state_frame head last y bs tx msg fence first region tab log buf (eq_trans Back Exit) _).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
refine(Next a z last ev rec ca sender sp m v _ AtZ).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qz2cad.

Module Qz2cae.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bc Qz21bf Qz229a Qz24c5 Qz23b0 Qz240a Qz21ab Qz235a Qz2424 Qz20f7 Qz2244 Qz2243 Qz2362 Qz22eb Qz182f Qz240b Qz2685 Qz252f Qz2680 Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz188a Qz44f Qzde Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz1c4d Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz1e Qz159 Qz68.
Import Qz2a47 Qz2a51 Qz1862 Qz670.
Import Qz2c54 Qz2c53 Qz2c4f Qz2c50 Qz2c4d Qz2ab3 Qz8f2 Qz4a.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem sender_nonce_read head region tab input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1e.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\band_state head bs tx msg fence first region tab log buf u /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L (owns & R & Own) Run Outer KeyGap LogBuf EndBuf Prior.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(function_body guestFn_get_account)g ->
state_frame g=state_frame x ->has_word g(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\preserves_regions g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Key.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(created_key_reads g bs tx msg fence first addr Key (proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(resident_setter_post input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia) Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(key_facts_of_lookup g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(account_region_frame input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get ltac:(lia) St RM Floor addr Kp Kb Addr). }
unshelve epose proof(nonce_to_commit x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:readable_key bs tx msg fence first u addr).
{ apply(readable_key_keep z u _ _ _ _ _ addr Keep).
apply(readable_key_regions bs tx msg fence first g z addr Preserve).
exact(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode). }
assert(HeldU:band_state head bs tx msg fence first region tab log buf u).
{ destruct(band_state_frame head x g bs tx msg fence first region tab log buf E Prior)as(Rg & Old).
pose proof(band_outer _ _ _ _ _ _ Outer Old)as Seed.
enough(Ok:band_state g bs tx msg fence first region tab log buf z).
{ destruct Ok as(Rz0 & Band);split;[exact(Keep _ Rz0)|].
destruct Rz0 as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
pose proof Outer as(_ & _ & G1 & G2).
intros q Iq.
assert(Range:w2n bs<=w2n q /\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(pose proof(proj1 Order);lia) ltac:(lia)),(Band q Iq);exact(Old q Iq). }
pose proof Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(account_band input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_account_band input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
enough(Band:setter_band g z ws bs)by exact(Band q0 ltac:(lia) High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get (N.le_trans _ _ _ Time T) Work Floor addr Kp Kb Addr Low Top (proj1(proj1 Ix))).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top (proj1(proj1 Ix)) Work Floor Kp Kb Addr Get (N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qz2cae.

Module Qz2caf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c13 Qz229a Qz2629 Qz2617 Qz1f38 Qz21ab Qz20f7 Qz2243 Qz22eb Qz1f1e Qz1f39 Qz26b4 Qz1f3a Qz2151 Qz8b7 Qz3 Qz1eb6 Qz1 Qz184e Qz1a9 Qzde Qz1aad Qzd52 Qz18 Qzdf7 Qz81 Qze3 Qz5 Qz1e Qz8f2.
Import Qz2262 Qz24cf Qz220e.
Import Qz2a6d Qz2c88 Qz2c4f Qz2c50 Qz2c4d Qz2ab3.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem sender_nonce_commit head region tab input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->readable_key bs tx msg fence first u addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf u ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run Outer AboveBuf EndBuf (Rt & Old).
split.
{ exact(proj1(Qz2a6d.launch_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run _ Rt)). }
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q (proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
destruct(cache_slot_below_block s ws bs item (proj1 Cx) Placed)as(Base & Span).
refine(band_frame_trans _ _ _ _ _ _ _ Old _).
exact(commit_protected bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr L ws item kb tab
M0 (reached_trans _ _ _ _ _ _ Site Path) Base Span Sep Order High After (conj RM(conj Index(conj Floor All)))
K At (Cache ws item kb Cx) Arg Key Run (band_outer _ _ _ _ _ _ Outer Old) ltac:(lia) AboveBuf EndBuf).
Qed.
End Loss.
End Qz2caf.

Module Qz2cb0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2420 Qz297d Qz2408 Qz2406 Qz297a Qz269e.
Import Qz21de Qz2373 Qz238f Qz2983 Qz2617 Qz2618 Qz24c5 Qz2421 Qz2985 Qz2986 Qz1cfe Qz2243 Qz2531 Qz22eb Qz182f Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qzde Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz1e Qz8f2.
Import Qz2a6b Qz1862 Qz2a43 Qz2a49 Qz2a6c Qz2a6d.
Import Qz2cae Qz2caf Qz2c4f Qz2ab3.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_nonce_entry (start:S) kb (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\band_state head bs tx msg fence first region tab log buf en /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Definition band_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\band_state head bs tx msg fence first region tab log buf after /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_band_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
outer_seed head bs tab ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_nonce_entry start kb post last ev rec ca o ->
exists hit,band_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack Outer AboveBuf EndBuf
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Res & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(sender_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run Outer KeyGap ltac:(lia) EndBuf Res)
as(u & t & v & At & A & KeyU & Lu & Ry & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
pose proof(sender_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit Outer AboveBuf EndBuf Ry)as Rel.
destruct(storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split.
{ exact(band_state_frame head t after bs tx msg fence first region tab log buf E Rel). }
split;[exact(storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(Qz1cfe.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qz2cb0.

Module Qz2cb1.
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
Import Qz8c3 Qz1574 Qz1575 Qz182d Qz22f3 Qz8d7 Qz8b7 Qzd4 Qz3 Qz1 Qz8d5 Qz184 Qz18 Qz81 Qz54 Qz203d Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz16da Qz6a5 Qz159 Qzebc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Import Qz1c5b Qz8c3 Qzd65 Qz1c6 Qz2c4e Qz2ab3 Qz2c4d Qz26ec Qz8d7 Qz8b7 Qzd4 Qz3 Qz1b0b Qz1 Qz158 Qz44f Qz4a Qz23 Qz1297 Qz1281 Qz1c50 Qz18 Qz186f Qz12bf Qz185f Qz185e Qze1c Qz1c51 Qz1c4f Qz1c4d Qz1c53 Qz2ac Qz5d5 Qzcdb Qz81 Qzf19 Qz54 Qz1620 Qze3 Qze99 Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz8f2 Qz159 Qzddd Qz1c58.

Import Qz2c53 Qz2c52 Qz203d.
Import Qz2c54 Qz2c4f Qz2c50.
Theorem deploy_mark_protected {F}(x y:state 64 F) addr val bs pl rows n bo arr tx log builder msg fence first head region outer buf:
mapped x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at x bs 72 20 addr ->has_word x(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region outer log buf x ->
band_state head bs tx msg fence first region outer log buf y.
Proof.
intros M RM Q A Mark Initial Gap L (Rt & Old).
pose proof(band_outer _ _ _ _ _ _ Initial Old)as Seed.
set(owns:=band_owns region bs buf)in *.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning x bs tx msg fence first O)by exact(combine_runtime_regions x bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
assert(Post:runtime_tables_owning y bs tx msg fence first O /\outer_seed y bs outer /\frozen O bs x y).
{
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_block_mark x y bs (table_address row) val (proj1 M) Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in A,Input;rewrite A in Input;injection Input as <-.
refine(owner_outer_set outer bs tx msg fence first O BsR TxR MsgR x x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body (conj RO(conj Seed(fun _ _=>eq_refl)))).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot).
}
destruct Post as(ROz & (_ & Final & _) & Fz).
split;[exact(runtime_subset y bs tx msg fence first owns O ROz (fun b len Own=>or_introl Own))|].
refine(band_frame_trans _ _ _ _ _ _ _ Old _).
pose proof Seed as(Name & Root & Bt & Tk).
intros a [Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(block_key_address bs),(receipt_region_size (block_key_address bs)(band_end buf)).
split;[left;right;auto|unfold contained_word,receipt_region_size;rewrite band_end_exact by lia;lia].
- apply Fz;split;[rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End Qz2cb1.

Module Qz2cb2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz23f4 Qz238f Qz23f9 Qz235a Qz2243 Qz2362 Qz2351 Qz28f8 Qz1f39 Qz21a8 Qz8b7 Qz3 Qz1 Qz1c1f Qz188a Qzde Qzd52 Qz7 Qz18 Qz2ac Qz81 Qz54 Qz55 Qz6f5 Qzf86 Qzf0d Qz5 Qz68.
Import Qz2a4b Qz1862 Qz2a49 Qz2978.
Import Qz2c95 Qz2c4f Qz2ab3 Qz8f2.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem creation_warm_band (start x t:S) ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros a M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write Layout Outer KeyGap B128 Held.
destruct(creation_site x ev rec 112 Fr Gap (proj1(proj2 Wa)) eq_refl)as(_ & _ & _ & _ & Cell).
unfold warm_call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:Qz81.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:has_word(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
exact(band_state_frame head z (set_locals (locals x)z) bs tx msg fence first region tab log buf eq_refl
(launch_warm_call_band head region tab x z ev rec warm_args p l sh _ bs pl rows n bo arr tx log buf msg fence first
M Fr Ga (proj1(proj2 Wa)) Lx Enter Body I (ex_intro _ ca(conj Arg Safe)) Outer KeyGap B128 Held)).
Qed.
Definition band_warmed_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
(storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf w) /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem reach_warm_band (start:S) kb (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
band_state head bs tx msg fence first region tab log buf post ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->
creation_warming post last o ->band_warmed_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Outer KeyGap B128 Warm.
destruct(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word in Kw;rewrite (discard_call_locals _ _ _ _ Call) in Kw;exact Kw).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
pose proof(storage_layout_frame start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(creation_warm_storage s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(creation_warm_band start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Outer KeyGap B128
(band_state_frame head post u bs tx msg fence first region tab log buf Eq Held)).
Qed.
End Loss.
End Qz2cb2.

Module Qz2cb3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz4f5 Qz2299 Qz2685 Qz23 Qz8b8 Qz11c8 Qz55 Qz1828.
Import Qz21bf Qz23fa Qz238f Qz2978 Qz21ab Qz235a Qz20f7 Qz2243 Qz2362 Qz2404 Qz26c8 Qz2680 Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz1899 Qz188a Qz44f Qzde Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qzf0d Qz5 Qz1e Qz68.
Import Qz2a50 Qz2a67 Qz2a49 Qz1862 Qz2a43 Qz269e Qz21c0.
Import Qz2cb2 Qz2c7a Qz2c4f Qz2ab3 Qz2c66 Qz8f2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Theorem created_alive_band head region tab ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->Held en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work (owns & R & Own) Live Run Outer KeyGap LogBuf EndBuf Prior.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning x bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en x _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries x bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_intror(conj Tk Bk)) eq_refl (proj1 Ix) Outer KeyGap LogBuf EndBuf
(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Prior))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(band_operand head y _ bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf _ Keep).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal (fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_alive_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf v) /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_alive_band input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
band_alive_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf
(u & w & fin & _ & _ & _ & At & Key & L & (LayoutX & Res) & _ & High & (owns & R & Own) & Run & Exit).
destruct(run_alive w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(resident_alive input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block w ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q (proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:setter_band en z ws bs).
{ exact(resident_alive_band ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read). }
split.
2:{ refine(band_state_frame head z v bs tx msg fence first region tab log buf eq_refl _).
exact(created_alive_band head region tab ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read Outer KeyGap LogBuf EndBuf (band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res)). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qz2cb3.

Module Qz2cb4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz2408 Qz2406 Qz238f Qz2979 Qz2407 Qz23c5 Qz2243 Qz269e Qz21c0 Qz1f39 Qz8b7 Qzd4 Qz1 Qzde Qz1b44 Qzd52 Qz18 Qze67 Qz2ac Qz81 Qz54 Qze3 Qzf0d Qz5.
Import Qz2a68 Qz297a Qz2a43 Qz1862.
Import Qz2c4f Qz2ab3 Qz2c90 Qz8f2.
Import Qz2cb3.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_deploy_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf v) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_deploy_band start kb post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->

outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_alive_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf v) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last /\refund_path v last) \/
band_deploy_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Outer Order EndBuf (v & final & At & Key & L & Lv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
split;[|exact(refund_trans v final last (gas_refund_path v final ev Fr (conj G(conj D(conj B W))))(refund_same final last Exit))].
exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(refund_storage start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(band_refund head v u bs tx msg fence first region tab log buf Outer Order EndBuf (gas_refund_path v u ev Fr Move) (proj2 Lv))as Held.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj (conj StoredU Held)(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qz2cb4.

Module Qz2cb5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz2299 Qz21ab Qz20f7 Qz240b Qz2685 Qz2151 Qz23 Qz8b8 Qz55 Qzbfc.
Import Qz21bf Qz2408 Qz2406 Qz238f Qz297a Qz297b Qz240d Qz235a Qz2243 Qz2362 Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qzf0d Qz5 Qz1e Qz68.
Import Qz2a69 Qz2a51 Qz2a49 Qz1862.
Import Qz2c4f Qz2ab3 Qz2c90 Qz8f2.
Import Qz2cb4 Qz2c54 Qz2c50 Qz2c4d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Definition deploy_checks:=match function_body guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_account_band head region tab input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
exists x last,reached (function_body guestFn_account_deployable) en deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf x) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored (owns & R & Own) Live Run Outer KeyGap LogBuf EndBuf Prior.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(resident_account input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys (reached_trans _ _ _ _ _ _ Visit ReadSite) U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(owning_state_frame mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block en ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries e bs tx msg fence first target
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Al (proj2(proj2 Ix)))as(Tk & Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ destruct(band_state_frame head en e bs tx msg fence first region tab log buf eq_refl Prior)as(Re & Old).
destruct(resident_account_band input ctxt s0 k e mid value lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P Get (N.le_trans _ _ _ Time T) (proj1 Ix) Sponge target Tk Bk eq_refl Re
(band_outer _ _ _ _ _ _ Outer Old) KeyGap LogBuf EndBuf)as(Rmid & Band).
exact(band_state_frame head mid x bs tx msg fence first region tab log buf eq_refl
(conj Rmid(band_frame_trans _ _ _ _ _ _ _ Old Band))). }
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(resident_getter_band input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top (proj1 Ix) Work Sponge Tk Bk eq_refl Get (N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_checked_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf x) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_checks_band input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
band_checked_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf
(w & fin & At & Key & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account_band head region tab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Qz21a8.storage_layout_frame start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read Outer KeyGap LogBuf EndBuf (band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res))
as(x & exit & SiteX & KeyX & Held & Lx & (Sx & Rx0) & Keep & Rest & Done).
pose proof(conj Sx Rx0)as StoredX.
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qz2cb5.

Module Qz2cb6.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd65 Qz1c13 Qz240f Qz2417 Qz2416 Qze2e Qz8b8 Qz203d Qze97 Qz1cf9.
Import Qz21bf Qz2408 Qz2406 Qz238f Qz2299 Qz297c Qz2414 Qz21ab Qz235a Qz20f7 Qz2243 Qz2362 Qz2418 Qz2680 Qz1f39 Qz241b Qz2151 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qzd52 Qz18 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1e Qz68.
Import Qz1659 Qz2a6a Qz1862 Qz2a49 Qz182f Qz26ca Qz670 Qz159.
Import Qz2c4f Qz2ab3 Qz2c90 Qz8f2.
Import Qz2cb1 Qz2cb5 Qz2c4d Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem root_protected head region tab ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_ws_storage_root_of)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
cache_prefix o ws item kb bs pl rows n bo arr tx log builder msg fence first ->
C en ->evaluate(function_body guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
preserves_reservations en z bs tx msg fence first ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) Run.
destruct Layout as(w & q & items & Work & _ & Placed & _ & Original & _).
destruct(live_cache_unique o ws item w q (proj1 Source)(proj1 Original))as(-> & ->).
pose proof(cache_slot_below_block o ws bs item (proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(root_window input ctxt s0 k en z lower ws hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) Front Now Below Run Low Cap Sp)as(stop & Out).
intros Pass Seed KeyGap EndBuf (Rx & Old);split;[exact(Pass _ Rx)|].
intros q I;rewrite <- (Old q I).
apply(window_low _ _ _ _ _ _ Out);pose proof Seed as(_ & _ & Bt0 & Tk);
destruct I as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Definition band_collision_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf z) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_collision_band input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->
band_checked_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
band_collision_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al Seed KeyGap B128 EndBuf
(x & exit & z & v & final & At & Key & L & (Stored & Res0) & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0 (proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\band_state head bs tx msg fence first region tab log buf u /\setter_band x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Px & Band & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)(conj (band_state_frame head a b bs tx msg fence first region tab log buf E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj (fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & Pm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(deploy_mark_band ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(deploy_mark_protected m y ca r bs pl rows n bo arr tx log builder msg fence first head region tab buf
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Seed KeyGap B128 Pm)as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj (fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La & Ra & Pa & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(root_paid_band ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(root_protected head region tab ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held Seed KeyGap EndBuf Pa)as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj (fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Pz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia) High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qz2cb6.

Module Qz2cb7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2420 Qz297d Qz2408 Qz2406 Qz297a Qz269e.
Import Qz21de Qz2373 Qz238f Qz2983 Qz2617 Qz2618 Qz24c5 Qz2421 Qz2985 Qz2986 Qz1cfe Qz2243 Qz2531 Qz22eb Qz182f Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qzde Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz1e.
Import Qz2a6b Qz1862 Qz2a43 Qz2a49 Qz2a6c Qz2a6d.
Import Qz2c4f Qz2ab3 Qz2c90 Qz8f2.
Import Qz2cb0 Qz2cb6.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem reach_nonce_band start kb (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_collision_run s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
band_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F Outer KeyGap EndBuf
(p & v & final & At & CA & Val & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:has_word u(strlit "sender_address")addr)by(unfold has_word;rewrite Loc by(right;reflexivity);exact Sender).
destruct(nonce_run u stop hit addr o (path_mapped _ _ _ _ Mp To) K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal (@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(gas_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(refund_storage start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path p en ev Fr G) Stored)as Storage.
pose proof(band_refund head p en bs tx msg fence first region tab log buf Outer KeyGap EndBuf (gas_refund_path p en ev Fr G) Res)as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End Qz2cb7.

Module Qz2cb8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bf Qz238e Qz238d Qz229a Qz21ab Qz235a Qz20f7 Qz2244 Qz2243 Qz2362 Qz2530 Qz22eb Qz2685 Qz2680 Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qze67 Qz5d5 Qz81 Qz8b8 Qz54 Qze3 Qz1828 Qz5 Qz1e Qz68.
Import Qz2a47 Qz2a51 Qz2a49 Qz1862 Qz2a43 Qz21c0.
Import Qz2c54 Qz2c53 Qz2c90 Qz2c4f Qz2c50 Qz2c4d Qz2ab3 Qz8f2.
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

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_sender_band head region tab input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1e.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf pre ->
band_state head bs tx msg fence first region tab log buf post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post Outer KeyGap LogBuf EndBuf Prior.
pose proof(proj1(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block pre ws bs item (proj1 Cx) Placed)as(Low & End).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
refine(band_state_frame head z post bs tx msg fence first region tab log buf eq_refl _).
assert(Initial:band_state head bs tx msg fence first region tab log buf g).
{ refine(band_refund head pre g bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf (refund_memory pre g _) Prior).
destruct Frame as(Gl & Dom & Byte & Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct Initial as(Rg & Old).
pose proof(band_outer _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state g bs tx msg fence first region tab log buf z)
by exact(conj(proj1 Held)(band_frame_trans _ _ _ _ _ _ _ Old (proj2 Held))).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(account_band input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+ assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(created_key_reads g bs tx msg fence first target Key (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_account_band input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End Qz2cb8.

Module Qz2cb9.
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
Import alignment.
Import Qz2426 Qz26c6 Qz297d Qz23f3 Qz241f Qz2982 Qz23f8 Qz229a Qz2979 Qz297a Qz2438 Qz2983 Qz26c7 Qz2984 Qz2428 Qz2978 Qz297c Qz2617 Qz2421 Qz2987 Qz2530 Qz269e Qzd4 Qz1 Qz450 Qz188f Qz1386 Qz4a Qz1be1 Qz41a Qzdf7 Qz12ab Qz3ca.
Import Qz2a65 Qz2a5f Qz2a66 Qz2a6e Qz2a67 Qz2a68 Qz2a69 Qz2a6a Qz2a6b Qz2a43.
Import Qz21bf Qz20b0 Qz238a Qz2375 Qz2376 Qz297e Qz297f Qz2980 Qz181e Qz2981 Qz21ad Qz235a Qz20f8 Qz2243 Qz21bb Qz252a Qz2515 Qz2351 Qz1f39 Qz21a8 Qz2352 Qz1649 Qz8b7 Qz3 Qz1c1f Qz188a Qz44f Qz1a9 Qz2c2 Qzde Qz8b1 Qz480 Qz1aac Qzd52 Qz473 Qz133e Qz1c1d Qzf45 Qze0 Qz18 Qz1da Qz2c Qz2ac Qz5d5 Qz15af Qze93 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz68.
Import Qz22eb.
Import Qz2353 Qz1374 Qz3d1.
Import Qz20fa Qz269b.
Import Qz2a5e Qz2a41 Qz1862 Qz2389 Qz477.
Import Qz2c4f Qz2c90 Qz2ab3 Qz2cad Qz2cb7 Qz2cb0 Qz2cb8 Qz2cb2 Qz2cb3 Qz2cb4 Qz2cb5 Qz2cb6.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_band_case head region tab (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
band_state head bs tx msg fence first region tab log buf pre ->
band_state head bs tx msg fence first region tab log buf y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_body_band head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->outer_seed head bs tab ->128<=w2n buf ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
creation_open_band head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_band_case head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Next. unfold creation_band_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit) Initial.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(creation_sender_band s bs pl rows n bo arr tx log buf address msg fence first lo
head region tab input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP Outer KeyGap ltac:(lia) EndBuf Initial)as Wpost.
pose proof(creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_refund_path _ _ ev rec o Mp Fr Sep (proj1(proj2(proj1(proj1 LivePost)))) Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(band_refund head _ y bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Back Wpost)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(contract_allocation h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
pose proof(reach_alive_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia) EndBuf
(reach_warm_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Wpost Outer KeyGap B128 Warm))as Alive.
destruct(reach_deploy_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Outer (proj2 Order) EndBuf Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(band_refund head _ y bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Back (proj2 Sv))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold gas_cell in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:gas_cell pre pm0 32=gas_cell s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold gas_cell in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(reach_checks_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia) EndBuf Deploy)as Checks.
pose proof(reach_collision_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Outer KeyGap B128 EndBuf Checks)as Collision.
pose proof(reach_nonce_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Outer (proj2 Order) EndBuf Collision)as Nonce.
destruct(reach_band_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Outer AboveBuf EndBuf Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Wafter & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(collision_refund after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(collision_refund_path after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y after stop ev rec r Me Fr Sep F Out (eq_trans Exit Final) Rf Pf)as(Sy & Back).
split;[exact(band_refund head _ y bs tx msg fence first region tab log buf Outer (proj2 Order) EndBuf Back Wafter)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Wafter).
+ intros l L;rewrite Hi,Slots,(Fields 88 (or_intror eq_refl))in L by lia;exact(log_between_switch _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
* unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links s after ev rec _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q0 ([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End Qz2cb9.

Module Qz2cba.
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
Import Qz21bf Qz20b0 Qz238a Qz2375 Qz2376 Qz297e Qz297f Qz2980 Qz181e Qz2981 Qz21ad Qz235a Qz20f8 Qz2243 Qz21bb Qz252a Qz2515 Qz2351 Qz1f39 Qz21a8 Qz2352 Qz1649 Qz8b7 Qz3 Qz1c1f Qz188a Qz44f Qz1a9 Qz2c2 Qzde Qz8b1 Qz480 Qz1aac Qzd52 Qz473 Qz133e Qz1c1d Qzf45 Qze0 Qz18 Qz1da Qz2c Qz2ac Qz5d5 Qz15af Qze93 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz68.
Import Qz22eb.
Import Qz2353 Qz1374 Qz3d1.
Import Qz20fa Qz269b.
Import Qz2a5e Qz2a41 Qz1862 Qz2389 Qz477.
Import Qz2c4f Qz2ca6 Qz2cb9 Qz2cad Qz2ca8 Qz2c92 Qz2ab3.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem create_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
outer_seed anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf s ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP Outer BaseBS B128 AboveBuf EndBuf Prior.
pose proof Old as(Target0 & Marks & _).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
pose proof(creation_launch_band anchor region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Root Site Time Floor SP Before After Layout Good ltac:(exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1(proj1 X))))))
Outer BaseBS AboveBuf EndBuf KeyGap)as Launch.
pose proof(launch_open_band anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Root Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Launch)as Opened.
pose proof(creation_body_band anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Root Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Opened)as Next.
refine(launch_band_dispatch s t anchor region tab op bs tx log buf msg fence first
Ms Outer (proj2 Order) EndBuf ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->launch_flow rr ->
band_state anchor bs tx msg fence first region tab log buf pre).
{ intros pre rr Prefix Fl0.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz68.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(creation_band_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys s lower h pre false second rr ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E) Outer KeyGap ltac:(lia) EndBuf Prior)as(_ & _ & Held);exact Held. }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
split;[exact(band_state_frame anchor pre y bs tx msg fence first region tab log buf Y (Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(startup_stack_data pre y ev rec(f_equal (@memory_globals _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz68.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _ (Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qz2cba.

Module Qz2cbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2cba Qz2c4f Qz2c5f Qz181e Qz20fa Qz21ae Qz21ad Qz2ab3 Qz205f Qz208f Qz2515 Qz1f39 Qz21a8 Qz1f4d Qz8b7 Qz3 Qz1 Qz44f Qz1b3 Qz31b Qzd52 Qz133e Qz18 Qz1da Qz2c Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import ListNotations.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import SourceSemantics.

Import ListNotations.
Definition band_cleanup {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf :=
let I:=band_state head bs tx msg fence first owns tab log buf in
(forall mid fin,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
state_frame y=state_frame fin ->I mid ->I fin).
Lemma band_writer_cover n:List.In n packet_writers ->
n=240 \/n=245 \/List.In n [241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164].
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)[240;245;241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164])packet_writers=true)
by(vm_compute;reflexivity).
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v & In & Eq);apply N.eqb_eq in Eq;subst v.
destruct In as[<-|[<-|In]];auto.
Qed.
Theorem band_without_create input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx x ->w2n sponge_frontier<=w2n pl ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->
readable_launcher bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
128<=w2n buf ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes+24<=w2n buf ->w2n buf<=w2n tx ->
band_cleanup head x t bs tx msg fence first region tab log buf ->
band_pending [241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf Fin.
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
assert(Kind:w2n op=240 \/w2n op=245).
{ destruct(band_writer_cover _ Writers)as[H|[H|H]];[auto|auto|contradiction]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(path_clock_bound _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(create_dispatch_band head region tab (w2n op) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path (reached_trans _ _ _ _ _ _ At Site) Time _ Floor KeyGap Kind Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(orders_memory msg tx x en eq_refl Orders)
(readable_same bs tx msg fence first x en Eq Read)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut & pre & A & B & C & L & E & Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End Qz2cbb.

Module Qz2cbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1833 Qz2011 Qz2ab3 Qz2c4d Qz1837 Qzd4 Qz3 Qz1edc Qz1684 Qz4a Qzd52 Qzdcb Qzf0d Qz670 Qzc08 Qz8f2 Qz159 Qz129f Qzd60.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
(* Journal targets are transaction rows or registered inner tables.
   They all start after the entire block interval, so even the block
   storage header can be protected without owning that header twice. *)
Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo:
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
transaction_fields_after_record x tx ->w2n tx<=lo ->w2n bs<=w2n tx ->
journal_group x log bs (w2n tx-w2n bs).
Proof.
intros(prior & State & Floor) Fields End Low.
destruct State as(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & Bind & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>exists i,w2n i<w2n count /\gas_cell x(journal_slot log i)0=Word tab).
destruct(select_journal_rows P allrows)as(items & ND & Sub & Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _ (conj ND _)))))).
- split.
+ intros r I;destruct(Sub r I)as(J & Q).
destruct(proj1 Group r J)as(R & Apart);split;[exact R|].
intros d l c k [[-> ->]|[-> ->]] Seg.
* destruct Q as(i & Lt & T).
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
assert(Bound:forall off,List.In off [16;32;48;64] ->gas_cell x tx off=Word(table_address r) ->
w2n tx<=w2n(table_address r)).
{ intros off Io S;destruct(journal_mutable_spec off Io)as(spec & Tin & _ & Eq);subst off.
pose proof(Fields spec _ Tin S);lia. }
pose proof(reusable_segment_above_address x hp r c k R Seg).
assert(A:w2n tx<=w2n(table_address r)).
{ destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- apply(Bound off);[cbn in Io|-*;tauto|exact S].
- apply(Bound 32);[cbn;auto|congruence].
- pose proof(Floor _ Reg);lia. }
unfold segment_apart;lia.
* apply(Apart log journal_bytes c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+ intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;contradiction. }
intros i tab Lt T;apply Cover;[exists i;auto|].
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off [16;32;48;64] ->gas_cell x tx off=Word tab ->
exists r,table_address r=tab /\List.In r allrows).
{ intros off Io S;destruct(journal_mutable_spec off Io)as(spec & Tin & _ & Eq);subst off.
destruct(row_binding_member x tx _ _ spec Bind Tin)as(pre & q & post & E & ((_ & Sq) & _)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
+ apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+ apply(SlotMember 32);[cbn;auto|congruence].
+ destruct(Cv tab Reg)as(q & I & E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.

Lemma journal_band_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns tab buf:
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
transaction_fields_after_record x tx ->w2n tx<=lo ->88<=w2n bs ->
w2n(block_key_address bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
outer_seed x bs tab ->runtime_tables_owning x bs tx msg fence first owns ->
group_pass x y log ->band_frame x y bs tab log buf.
Proof.
intros Live Fields End Low Key LogHi Hi Seed Rt Pass.
destruct Rt as(h & os & fs & ws & Hp & _ & _ & Bt & Tx & Fm & M & H & _).
assert(Fit:forall u,heap_ptr_at x u ->w2n bs+(w2n tx-w2n bs)<=w2n u).
{ intros u Hu;unfold heap_ptr_at in Hp,Hu;rewrite Hu in Hp;injection Hp as <-;lia. }
destruct(Pass bs (w2n tx-w2n bs) (fun _=>False) Low ltac:(lia) Fit
(journal_before_transaction x bs pl rows n bo arr tx log address builder msg fence first lo Live Fields End ltac:(lia)))as(_ & Words).
destruct Seed as(_ & _ & L & R).
intros a P;apply Words;unfold contained_word.
destruct P as[A|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt log);lia);lia.
Qed.
End Qz2cbc.

Module Qz2cbd.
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
Import Qzd65 Qz2c50 Qz2cbc Qz2c4e Qz1c09 Qz1736 Qz2ab3 Qz182c Qz2c4d Qz182f Qz184b Qz2761 Qz8b7 Qzd4 Qzd62 Qz1b3 Qz1b4 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz54 Qzed2 Qzd66 Qz2e4 Qzf0d Qz5 Qzc08 Qz8f2 Qz1778 Qz1779 Qz10e4.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzf0d Qz204b Qz1f4d Qzd4 Qz184b Qz1736 Qzd52 Qz2050 Qz54 Qz81 Qz2044 Qz150a Qz46c Qz1b3 Qz46d Qz1727 Qz2e4 Qz17c Qz15af Qz1 Qz464 Qz1bc.
Import Qz2cbb Qz2c4f Qz1828.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop)bs buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Let I:=(fun x:state 64 F=>runtime_tables_owning x bs tx msg fence first X /\band_frame head x bs tab log buf).


Definition band_child (x y:state 64 F):Prop:=
forall mid ep fin,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->evaluate(child_arm,ep)=(None,fin) ->
state_frame y=state_frame fin ->G ep ->I ep ->I fin.

Theorem band_cleanup_child x y:
mapped x ->G x ->L x ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(block_key_address bs)<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
outer_seed head bs tab ->band_child x y ->
band_cleanup head x y bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Seed Child mid fin Site Frame Done Run End (Rm & Km).
destruct(finish_branches_root mid fin Done Run)as(ep & _ & Epi & Branch).
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply beacon_live_frame;[exact Frame|exact Live]).
pose proof(band_outer _ _ _ _ _ _ Seed Km)as Em.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit Before After ltac:(lia) Addr Epi)as((Ge & Pres) & _ & _ & _ & Pass).
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Gap & _);lia).
pose proof(journal_band_frame mid ep bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) X tab buf
Lm (proj2(proj1(proj2 Gm))) Order Low Key Hi Bt Em Rm Pass)as K.
pose proof(conj(Pres X Rm)(band_frame_trans _ _ _ _ _ _ _ Km K):I ep)as Ie.
destruct Branch as[(Stop & Root)|(Test & At & Arm)].
- destruct(evaluate_invariants _ _ _ _ Root)as(D & _ & B & _).
pose proof(mapped_preserved _ _ _ _ Epi M)as Me.
split.
+ refine(runtime_tables_heap_frame ep fin _ _ _ _ _ X (proj1 Ie) D B _ _).
* intros k InK;refine(run_keeps_key k(fun _=>false)_ (root_finish,ep)(proj1 Me) _ _ _ Root).
-- apply forallb_forall;intros item _;reflexivity.
-- destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
* intros;now rewrite(root_restore_memory _ _ Root).
+ intros q InQ;rewrite(root_restore_memory _ _ Root);exact(proj2 Ie q InQ).
- exact(Child mid ep fin Site Frame Epi Test At Arm End Ge Ie).
Qed.
End Driver.
End Qz2cbd.

Module Qz2cbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz46c Qz8f Qz2ee Qz3c8 Qz2c2 Qz15af Qz5 Qz18 Qz1576 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz182c Qz107e Qz8b1.
Import Qz1729 Qz1684 Qz1736 Qz8b7 Qzd52.
(* The selected child arm already supplies the placed stack at its exit.
   The handler leaves the two frame pointers and empty word unchanged. *)
Import Qz2c55 Qz2c4f Qz2ab3 Qz8f2.
Theorem band_catch {F}(head s t:state 64 F)bs tx log buf msg fence first region tab:
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
mapped s ->band_state head bs tx msg fence first region tab log buf s ->
driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Seed KeyGap EndBuf Ms Old Stack Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(band_low head s _ bs tx msg fence first region tab log buf Seed KeyGap EndBuf D B Keys _ Old).
intros q Q;apply Words;lia.
Qed.
End Qz2cbe.

Module Qz2cbf.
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
Import Qzd65 Qz2c50 Qz2cbc Qz2c4e Qz1c09 Qz1736 Qz2ab3 Qz182c Qz2c4d Qz182f Qz184b Qz2761 Qz8b7 Qzd4 Qzd62 Qz1b3 Qz1b4 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz54 Qzed2 Qzd66 Qz2e4 Qzf0d Qz5 Qzc08 Qz8f2 Qz1778 Qz1779 Qz10e4.
Import Qz2cbd Qz2cbe Qz205a.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzf0d Qz204b Qz1f4d Qzd4 Qz184b Qz1736 Qzd52 Qz2050 Qz54 Qz81 Qz2044 Qz150a Qz46c Qz1b3 Qz46d Qz1727 Qz2e4 Qz17c Qz15af Qz1 Qz464 Qz1bc.
Import Qz2cbb Qz2c4f Qz1828.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop)bs buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Let I:=(fun x:state 64 F=>runtime_tables_owning x bs tx msg fence first X /\band_frame head x bs tab log buf).


Definition band_finish_body (x y:state 64 F):Prop:=
forall mid ep fin en z result,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->evaluate(child_arm,ep)=(None,fin) ->
state_frame y=state_frame fin ->state_frame en=state_frame ep ->
reached child_arm ep Qz325.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
G en ->I en ->I z.

Theorem band_cleanup_body x y:
mapped x ->G x ->L x ->driver_stack_placed y ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
outer_seed head bs tab ->band_finish_body x y ->
band_cleanup head x y bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf.
Proof.
intros Mx Gx Live Stack Fit Low Before Key Hi Bt After Addr Seed Child.
refine(band_cleanup_child head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y
Mx Gx Live Fit Low Before ltac:(lia) Hi Bt After Addr Seed _).
intros mid ep fin Site Frame Epi Test At Arm End Ge Ie.
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(mapped_preserved _ _ _ _ Epi M)as Me.
destruct(beacon_child_exit ep fin Me Arm)as(en & z & Same & Visit & Exit).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Pass:forall a b,state_frame b=state_frame a ->I a ->I b).
{ intros a b E;exact(band_state_frame head a b _ _ _ _ _ _ _ _ _ E). }
specialize(Child mid ep fin en z).
destruct Exit as[(rv & Return & FrameZ)|(exn & Throw & h & u & H & Catch & U)].
- exact(Pass z fin FrameZ (Child _ Site Frame Epi Test At Arm End Same Visit (or_introl(ex_intro _ rv eq_refl)) Return Gen (Pass ep en Same Ie))).
- pose proof(Child _ Site Frame Epi Test At Arm End Same Visit (or_intror(ex_intro _ exn eq_refl)) Throw Gen (Pass ep en Same Ie))as Iz.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Same;exact Me).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact(mapped_preserved _ _ _ _ Throw Men)).
apply(Pass u fin U).
refine(band_catch head h u bs tx log buf msg fence first _ tab Seed ltac:(lia) Bt Mh (Pass z h H Iz) _ Catch).
change(driver_stack_placed(state_frame y))in Stack;rewrite End,U in Stack;exact Stack.
Qed.
End Driver.
End Qz2cbf.

Module Qz2cc0.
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
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Import Qz1320 Qz1305 Qz12fe Qz12bc Qze97 Qze6f Qz1303 Qze93 Qz3d2.

Import Qz1327 Qz1328 Qz1317 Qz1c5.
Import Qz415 Qz132f Qz1330 Qz81 Qz40 Qza1 Qz713.
Import Qz1331 Qz12c1 Qz127b Qz1326 Qz131f Qz1329 Qz131d.
Import Qz1323 Qz1321 Qz414 Qz378 Qzc08 Qze67.
Import Qz1b69.
Import Qz1b6a Qz183c Qz181c Qz107e Qz181f Qz182c Qz8b7 Qzd62 Qz1765 Qz140e Qz129f Qz177b.
Import Qz1f42 Qz2c55 Qz2c4f Qz2ab3 Qz8f2 Qz182f Qzd65 Qz670.
Theorem retdata_band {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor s ev fence ->G s ->outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor (Inv & (Warm & Fields) & Old) (_ & _ & Bt & Tk) High EndBuf (R0 & Old0).
destruct(beacon_retdata_frame s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)
as(Early & Accounts & Names & FT).
destruct(retdata_lookup_frame s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(_ & (hp & old & fresh & warm & Lay & LK)).
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(hs & top & Hs & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1 Lay)as(H & _ & _ & _ & Tx & _ & MF & _).
assert(hs=hp)by(unfold heap_ptr_at in H,Hs;rewrite H in Hs;now injection Hs);subst hs.

split.
- exact(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm (proj1 Lay) Hst Al Span BG TG D B LK _ R0).
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
Import Qz1577 Qz48c Qz494 Qz477 Qz131b Qz2b4 Qz1576.
Theorem message_result_band {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor s ev fence ->G s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow Seed High EndBuf B0.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(beacon_retdata head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU & _).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

refine(band_low head u t bs tx msg fence first region tab log buf Seed High EndBuf D B _ Low _).
- intros k In;apply Keys;apply in_or_app;now right.
- exact(retdata_band head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab M Fr Ix Valid SetData Pl Bo Floor Inv Seed High EndBuf B0).
Qed.
End Qz2cc0.

Module Qz2cc1.
Import Qz1825 Qz1824 Qz1823 Qz44f.
Import Qzd7b Qzf0c.
Import Qz10e4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzde.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz181c Qz182a Qz181f Qz181e Qz1343 Qzd7b Qz16fc Qze1 Qz54 Qz6f5.

Import Qzebc.
Import Qz182b Qz2c4f Qz2c4e Qz2ab3 Qz182f Qz8f2 Qz2c50.
Import Qzd65 Qz238c Qz293a Qz2548 Qz25a9 Qz8b7 Qzef6 Qzf0c Qz48b Qzd4 Qz3 Qz492 Qz1b0b Qz1 Qzf18 Qz1317 Qz131b Qz2b4 Qz4a Qzde Qz8b1 Qz1305 Qz477 Qz18 Qz494 Qz48c Qz1b41 Qz10 Qze93 Qze97 Qz1828 Qzf0d Qz5 Qz670 Qzc Qz1577 Qz238b Qz159 Qz1331 Qz4f.
Theorem beacon_rollback_band {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage tab region:
mapped s ->has_word s(strlit "child")child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->child_access_rows s bound child account storage ->
child_message_links s child msg ->frame_record child ->
evaluate(rollback_child_call,s)=(None,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->region b len) ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call (_ & _ & Bt & Tk) High EndBuf IncludeR (Rt & Old).
pose proof(proj1 Inv)as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Gr & _).
destruct(rollback_warm_members s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_ & A & K).
pose proof Access as(AT & KT & _);pose proof Links as(LA & LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:linked_slot s msg 152).
{ intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists account;split;[rewrite AT,LA;apply load_cell_word|exact A]. }
assert(AK:linked_slot s msg 160).
{ intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists storage;split;[rewrite KT,LK;apply load_cell_word|exact K]. }
destruct(beacon_access_rollback en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover
(beacon_runtime_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv)
(proj1(proj1 Orders))
(beacon_link_frame s en msg 152 eq_refl AA)(beacon_link_frame s en msg 160 eq_refl AK) Links Fr Body)as(_ & _ & _ & _ & Early & _).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).
split.
- destruct(owned_access_rollback en last bs tx msg fence first (band_owns region bs buf) child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(preserve_reservations_frame s en _ _ _ _ _ eq_refl _ Rt)
ltac:(left;apply IncludeR;left;left;left;split;reflexivity)
ltac:(left;apply IncludeR;left;right;split;reflexivity)
ltac:(left;apply IncludeR;right;split;reflexivity) Body Debit)as(_ & Post & _).
exact(preserve_reservations_frame last (set_locals(locals s)last) _ _ _ _ _ eq_refl _ Post).
- pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _).
intros q Iq;change(memory last q=memory head q);rewrite Early;[exact(Old q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qz2cc1.

Module Qz2cc2.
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
Import Qz5 Qz3 Qz18 Qz6a5 Qz1 Qz4a Qzd4 Qz1305 Qz8b1 Qz1321 Qz378 Qzde Qz1323 Qz134b Qz134c Qz486 Qz2b2 Qz134d Qz135b Qz1353 Qz1350 Qz135a Qz2b5 Qz183c Qz107e Qz182c Qz8b7 Qz1765 Qz129f Qz177b Qz1b6b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
(* In addition to the indexed handles, protect the complete builder prefix
   when a successful child appends logs and merges the deletion set. *)
Import Qz1f45 Qz2c4f Qz2ab3 Qz182f Qz8f2.
Theorem beacon_success_band {F}(head s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->
(forall hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log s parent P /\repayment_union_sites s P) ->
evaluate(incorporate_success_call,s)=(None,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Gap Ch (Stack & Handles) Pl Bo (Inv & (Warm & Fields0) & Old) Sites E (_ & _ & Bt & Tk) High EndBuf (R0 & Old0).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp & old & fresh & warm & L).
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(success_heap_growth s t hp M Ptr Al Limit E)as(top & P & A & Span).
pose proof(success_layout_away s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [B|B];[exact(parent_log_band s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(success_call_owned_log_frame s t parent child hp R M Fr Gap (proj1 Stack) Ch Ptr Limit Band (or_introl(or_intror eq_refl)) Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,success_layout_cells bs tx msg ((old++fresh)++warm) parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i success_parent_fields ->gas_cell t parent i=gas_cell s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>success_layout_key s t None key I (proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).

assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
split.
- refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layout P A Span _ _ Dom Byte LK _ R0);apply Keys;cbn;auto.
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qz2cc2.

Module Qz2cc3.
Import Qzd65.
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
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Import Qz1320 Qz1305 Qz12fe Qz12bc Qze97 Qze6f Qz1303 Qze93 Qz3d2.

Import Qz1327 Qz1328 Qz1317 Qz1c5.
Import Qz415 Qz132f Qz1330 Qz81 Qz40 Qza1 Qz713.
Import Qz1331 Qz12c1 Qz127b Qz1326 Qz131f Qz1329 Qz131d.
Import Qz1323 Qz1321 Qz414 Qz378 Qzc08 Qze67.
Import Qz1b69.
Import Qz1b6a Qz183c Qz181c Qz107e Qz181f Qz182c Qz8b7 Qzd62 Qz1765 Qz140e Qz129f Qz177b.

Import Qz133e Qz1347 Qz1f42 Qz182b Qz48c Qz494 Qz477 Qzef6 Qzf0c Qz1333 Qz131b Qz2b4 Qzebc.
Import Qz2c55 Qz2c4f Qz2ab3 Qz8f2 Qz2cc0 Qz2cc1 Qzd65 Qz670.
Theorem failed_arm_band {F}(head s u t:state 64 F) child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in

joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor u parent fence ->G u ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf u ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor (Inv & Ord) Run Flow Seed KeyEnd EndBuf B0.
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

assert(FC:beacon_return_floor c parent fence).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->gas_cell c parent i=gas_cell u parent i).
{ intros i I;unfold gas_cell;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold beacon_return_floor;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(beacon_rollback_call head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) bound x y
M Name (fun _ _ W=>or_introl W) Inv Ord Ru (child_message_links_frame s u child msg Mem Links) Fc Roll)
as(Ta & Oa & _).
pose proof(beacon_failed_accounting head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
pose proof(beacon_rollback_band head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) bound x y tab _
M Name (fun _ _ W=>or_introl W) Inv Ord Ru (child_message_links_frame s u child msg Mem Links) Fc Roll
Seed KeyEnd EndBuf (fun _ _ W=>or_introl W) B0)as Ba.
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
refine(message_result_band head c t failed_message_result parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
(or_introl eq_refl) Mc Fr Ic Vc Pl Bo FC GC End Flow Seed KeyEnd EndBuf _).
refine(band_low head a c _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf D B (fun k _=>failed_accounting_key a c None k(proj1 Ma)Account) _ Ba).
destruct Fr as(Pf & Roof & _).
intros z Bound;apply(failed_accounting_frame a c parent None(proj1 Ma)Act Account z).
intros i I E;subst z;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616 in *.
rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.

Qed.
End Qz2cc3.

Module Qz2cc4.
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
Import Qz5 Qz1 Qzde Qz18 Qz81 Qz4a Qz8b1 Qz378 Qz17a Qz48c Qzf0c Qz133e Qz1305 Qz127b Qz2b5 Qz2b4 Qz1314 Qz2c8 Qz17b Qz1f43 Qz182c Qz1596 Qz1576 Qz107e Qz8b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz2c55 Qz2c4f Qz2ab3 Qz8f2 Qz2cc0 Qz2cc1 Qzd65 Qz670.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs tx msg fence first tab log buf:word 64)(region:word 64 -> N -> Prop).
Context (Seed:outer_seed head bs tab)(High:w2n(block_key_address bs)+64<=w2n tx)(EndBuf:w2n buf<=w2n tx).
Let Good:=band_state head bs tx msg fence first region tab log buf.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma protected_copy(s t:state 64 F) hi:
mapped s ->hi+32<dimword 64 ->selected_output_range s scratchStart hi ->
evaluate(cleanup_copy,s)=(None,t) ->Good s ->Good t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart hi(proj1 M) End Range Run)as K.
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ Kk) s t _ (proj1 M) Run). }
refine(band_low head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply K;now left].
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma protected_release(s t:state 64 F) (ev:word 64) r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(cleanup_release,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

refine(band_low head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply HK;lia].
Qed.


Import Qz148 Qz48a Qz2b2 Qzf0 Qz492 Qz494 Qz489 Qz477 Qz17c Qz3e4 Qz2dd Qz8b1.
Import Qz1f42 Qz131b Qz1b6b Qz134d Qzd4.

Lemma protected_before_release root(start s t:state 64 F) kind r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
evaluate(dispatch_before_release,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->selected_output_range u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(protected_copy u t hi
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.


Theorem protected_message_dispatch root(start s t:state 64 F) kind ev r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record ev ->active_child s ev ->hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>protected_before_release root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u ev).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(protected_release u t ev _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.




End Suffix.
End Qz2cc4.

Module Qz2cc5.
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
Import Qz5 Qz3 Qz18 Qz6a5 Qz1 Qz4a Qzd4 Qz1305 Qz8b1 Qz1321 Qz378 Qzde Qz1323 Qz134b Qz134c Qz486 Qz2b2 Qz134d Qz135b Qz1353 Qz1350 Qz135a Qz2b5 Qz183c Qz107e Qz182c Qz8b7 Qz1765 Qz129f Qz177b Qz1b6b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz2c55 Qz2c4f Qz2ab3 Qz8f2 Qz2cc0 Qz2cc1 Qzd65 Qz670.
Import Qz2b4 Qz2cc2 Qz1f45 Qz2cc3 Qz2cc4 Qzd62 Qz1f42 Qz131b Qz492.
Import Qz1f44 Qz48c Qz81 Qz133e Qzf0c Qz127b Qz1596 Qz378 Qz148 Qz1314 Qz494 Qz477.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem owned_band_dispatch root(start s u t:state 64 F) kind child parent previous rec r hi tab:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->active_child u parent ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->
has_word u(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch u ->
hi+32<dimword 64 ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->reached root start p u ->
evaluate(p,u)=(None,v) ->selected_output_range v scratchStart hi) ->

w2n child+280<=w2n parent ->
(forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log u parent P /\repayment_union_sites u P) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,u)=(Some r,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf u ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run Seed KeyEnd EndBuf B0.
apply(protected_message_dispatch head bs tx msg fence first tab log buf _ Seed KeyEnd EndBuf root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(failed_arm_band head s u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab
Joint Ch Fr Low Gap Parent M Name Active Buf (suspended_output_valid u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)
View Pl Bo (or_introl(proj1 Su)) Gu Arm OK Seed KeyEnd EndBuf B0).
- unfold returned_message_arm in Arm,Site.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Arm OK)as(c & Succ & End).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Succ)as(Gc & Ic & Fields).
injection View as Mem Dom Be.
assert(Zero:gas_cell c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold success_parent_fields;cbn;tauto).
unfold gas_cell;rewrite Mem;exact(proj1 SO). }
refine(message_result_band head c v cleanup_result parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ M) Fr Ic (or_introl Zero) Pl Bo (or_introl Zero) Gc End OK Seed KeyEnd EndBuf _).
exact(beacon_success_band head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
M Fr Above Name Active Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End Dispatch.
End Qz2cc5.

Module Qz2cc6.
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
Import Qz5 Qzde Qz18 Qz378 Qzf0c Qz133e Qz1305 Qz127b Qz182c Qz1596 Qz8b7 Qz1f45 Qz12c1 Qzd4 Qz3 Qz204e Qz1f46 Qz204f Qz487 Qzf2 Qz1311 Qz325 Qz1981 Qz1376 Qz1364 Qze93 Qz181c Qz181f Qz1576 Qzdde Qz107e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz2c55 Qz2c4f Qz2ab3 Qz8f2 Qz2cc0 Qz2cc1 Qzd65 Qz670.
Import Qz2cc5 Qzd62.
Theorem message_finish_band {F}(head s t:state 64 F) child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
startup_stack s child rec ->frame_link s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->suspended_operand_stack s parent ->frame_record parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->placed_frame_buffer s parent ->holds(suspended_output parent rec)(memory s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf s ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run Seed KeyEnd EndBuf B0.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) Link Kind Run)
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
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(I:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf).
assert(Iu0:I u).
{ refine(band_low head s u _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Keys;now right.
- intros;now rewrite Mem. }
assert(Gl:I last).
{ refine(owned_band_dispatch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
finish_body s s u last kind child parent previous rec result (w2n parent) tab Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Ev Iu Bu SO View
Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia) _ Above Sites Flow Dispatch Seed KeyEnd EndBuf Iu0).
intros p v Which _ Arm.
exact(beacon_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }

exact(band_state_frame head last t _ _ _ _ _ _ _ _ _ (eq_sym End) Gl).
Qed.
End Qz2cc6.

Module Qz2cc7.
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
Import Qzd65 Qz2c50 Qz2cbc Qz2c4e Qz1c09 Qz1736 Qz2ab3 Qz182c Qz2c4d Qz182f Qz184b Qz2761 Qz8b7 Qzd4 Qzd62 Qz1b3 Qz1b4 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz54 Qzed2 Qzd66 Qz2e4 Qzf0d Qz5 Qzc08 Qz8f2 Qz1778 Qz1779 Qz10e4.
Import Qz2cbd Qz2cbe Qz205a.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz2050 Qz81 Qz2044 Qz150a Qz46c Qz1b3 Qz46d Qz1727 Qz2e4 Qz17c Qz15af Qz1.
Import Qz2cbb Qz2c4f Qz1828.
Import Qz1833 Qz2011 Qz1736 Qz2060 Qz205f Qz182c Qz204b Qz2515 Qz182f Qz184b Qz1838 Qz1f4d Qzd4 Qz464 Qz1bc Qzd52 Qz133e Qz18 Qz54 Qzf0d Qz5.
Import Qz2672 Qz2012 Qz200f Qzd65 Qz8b7.
Import Qz2cbf Qz2673 Qz2cc6 Qz19ce.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context (head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop)bs buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Let I:=(fun x:state 64 F=>runtime_tables_owning x bs tx msg fence first X /\band_frame head x bs tab log buf).


Definition band_creation_body (x y:state 64 F):Prop:=
forall mid ep fin en z result,reached frame_iteration (dec_clock x) frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->evaluate(child_arm,ep)=(None,fin) ->
state_frame y=state_frame fin ->state_frame en=state_frame ep ->
reached child_arm ep Qz325.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
G en ->I en ->(exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\gas_cell en ptr 16=panSem.Word(n2w 2)) ->I z.


Theorem band_finish_split start x y:
mapped x ->G x ->L x ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->outer_seed head bs tab ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
readable_launcher bs tx msg fence first x ->
band_creation_body x y ->
band_finish_body head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Pl Bo Seed Sep Bank Joint Read Create
mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien.
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply beacon_live_frame;[exact Frame|exact Live]).
assert(Cut:clock mid<=clock x)by(pose proof(reached_clock _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
destruct(cleanup_entry start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en M Gm Gen Lm Fit Before After ltac:(lia) Addr Frame Cut Sep Bank Joint Read Epi Test Same)
as[(Entry & _)|Tag].
- assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi M)).
destruct Entry as(J & child & rec & parent & prev & kind & message & St & Link & Kind & Above & Saved & Fr & Lo & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & Rlog).
exact(message_finish_band head en z child rec parent prev kind message _ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab
Men Gen J St Link Kind Above Saved Fr Lo Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Eval Seed ltac:(lia) Bt Ien).
- exact(Create mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien Tag).
Qed.
End Driver.
End Qz2cc7.

Module Qz2cc8.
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
Import Qz1c09 Qz266b Qz25b3 Qz2945 Qz2341 Qz21ab Qz21ad Qz182c Qz2540 Qz200d Qz2343 Qz2344 Qz184b Qz293c Qz2677 Qz2940 Qz293d Qz292e Qz2ba1 Qz253f Qz2548 Qz25a9 Qz21f7 Qz1f39 Qz21a9 Qz266d Qz21f3 Qz107e Qz8b7 Qzd4 Qz1 Qz200f Qz4a Qz8b1 Qz127b Qz1305 Qzd52 Qz133e Qz18 Qz1311 Qz487 Qz48c Qze93 Qz54 Qz3ab Qz1576 Qzf0d Qz5 Qzdde Qz12c1.
Import Qz21ed.
Import Qz1f43.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2c55 Qz2c4f Qz2ab3 Qz8f2 Qz2cc0 Qz2cc1 Qzd65 Qz670.
Import Qz2cc3 Qzd62.
Lemma switch_band (head mid x:S) bs tx msg fence first tab log buf region parent prev:
state_frame x=state_frame(switch_parent mid parent prev) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf mid ->
band_state head bs tx msg fence first region tab log buf x.
Proof.
intros X Seed KeyEnd EndBuf B0.
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
refine(band_low head mid x _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Names;now right.
- intros;now rewrite MemX.
Qed.

Lemma failed_creation_band (before s mid x v:S) o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
mapped s ->mapped mid ->G mid ->replay_extension s mid bs tx msg ->recovery_safe s mid child ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) ->
state_frame x=state_frame(switch_parent mid parent prev) ->
mapped x ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf mid ->
band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) tab log buf v.
Proof.
intros G builder M Mid Gm Replay Safe Parked Return High X Mx Name Arm Flow PlF BoF Seed KeyEnd EndBuf B0.
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).

pose proof Safe as(Keep & Keys).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }

destruct(Replay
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
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(BufferX:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
refine(failed_arm_band head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix BufferX (or_introl Zero) View PlF BoF (or_introl Zero) Gx Arm Flow Seed KeyEnd EndBuf _).

exact(switch_band head mid x _ _ _ _ _ _ _ _ _ parent prev X Seed KeyEnd EndBuf B0).
Qed.
End Qz2cc8.

Module Qz2cc9.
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
Import Qz238c Qz2945 Qz21ac Qz21ad Qz293d Qz2548 Qz25a9 Qz1f39 Qz21a9 Qz1f45 Qz1f46 Qz21f3 Qz8b7 Qzd4 Qz492 Qz2b5 Qz1 Qz131b Qz495 Qz2b2 Qz200f Qz4a Qzde Qz8b1 Qz1305 Qzd52 Qz477 Qz18 Qz487 Qze93 Qz54 Qz5 Qz1577 Qz134d Qz238b.
Import Qz182c Qz1576 Qz107e.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2c55 Qz2c4f Qz2cc2 Qz8f2 Qz2ab3.
Theorem creation_result_band (head s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first region tab:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow Seed KeyEnd EndBuf B0.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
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
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
refine(band_low head s t _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Be _ _ B0).
- intros k InK;rewrite(f_equal (@globals _ _) End:globals t=globals z),<-G.
apply Keys;apply in_or_app;now right.
- intros;rewrite(f_equal (@memory _ _) End:memory t=memory z);apply W;assumption.
Qed.

Theorem creation_success_band (head u v:S) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
creation_success_ready head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf u ->
band_state head bs tx msg fence first region tab log buf v.
Proof.
intros builder Mu Fr Low Gap Above Ch Pl Bo
(Gu & Iu & Bank & Cu & Pu & Logs & Fu & ReservedLog & Clear & Capacity) Arm Ok Seed KeyEnd EndBuf B0.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(mapped_preserved _ _ _ _ Succ Mu)as Mc.
refine(creation_result_band head c v parent previous o bs pl rows n bo arr tx log buf msg fence first region tab
Mc Fr Low Gap Bc Ic Tail Ok Seed KeyEnd EndBuf _).
exact(beacon_success_band head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End Qz2cc9.

Module Qz2cca.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c09 Qz1c13 Qz2ba3 Qz266b Qz291a Qz2b87 Qz2bbc Qz2945 Qz2544 Qz29f8 Qz2ba4 Qz1f38 Qz1736 Qz2540 Qz2344 Qz2ba2 Qz253f Qz21f7 Qz1f31 Qz1f39 Qz21a8 Qz21a9 Qz266d Qz8b7 Qzd4 Qz17c Qz467 Qz3e4 Qz325 Qz2b4 Qz184e Qz200f Qz8b1 Qzd52 Qz3de Qz48a Qz18 Qz2ac Qz81 Qz54 Qz3ab Qze3 Qz5 Qz1e Qzf0.
Import Qz1f44 Qz184b Qz182c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1 Qz2cc4 Qz2c4f Qz2cc8 Qz2cc9 Qz2ab3 Qz8f2 Qzd65 Qzd62.
Lemma select_creation_band input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab:
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
epilogue_protected before en ->suspended_clear before msg ->
(exists ws item,live_cache before ws item /\live_cache en ws item) ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en ->
return_parent before en child rec parent prev (n2w 2) message rest ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) ->
mapped en ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1e.entry_call start Qz325.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
(forall sn mid,state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
returned_deposit en sn mid child message ->gas_cell mid child 160=panSem.Word(n2w 0) /\
(forall low,allocated_through low(globals en) ->allocated_through low(globals mid)) /\
((exists L,floored_rows en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L /\
~floored_rows mid bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L) ->
False) /\
(exists ws item,live_cache en ws item /\cache_placed mid ws bs /\cache_locations pl bs msg item /\
cache_prefix mid ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)) ->
creation_resume head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
let I:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf in
(forall sn mid,reached Qz325.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid ->
I en ->I mid) ->I en ->I z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache (sn & mid & u & last & Site & Frame & K & Ch & Ms & Pre &
Gm & Mm & Records & Replay & High & Keys & Choice & At & Child & Kind & Msg &
Shift & Dispatch & End & Mark & Mem & Saved) Outer KeyEnd EndBuf I ProtectPrefix Ie.
pose proof(ProtectPrefix sn mid Site Frame K Ch Ms Pre Gm Ie)as Im.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(installed_frame_words input ctxt s0 k _ _ u(strlit "evm_empty") D StartU (or_introl eq_refl))as(e0 & Empty0).
pose proof Target as(_ & _ & _ & _ & _ & _ & _ & ParentFrame & _).
assert(Arms:forall t o,evaluate(dispatch_before_release,u)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
I t).
{ intros t o PrefixRun Flow.
destruct(creation_arm_at _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)
as(p & v & Name & Which & Seen & Run & FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in *.
assert(Eq:state_frame x=state_frame u)by reflexivity.
enough(BothEnd:I v)by exact(band_state_frame head v t _ _ _ _ _ _ _ _ _ FrameV BothEnd).
assert(Cell:gas_cell u child 160=gas_cell mid child 160).
{ unfold gas_cell;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z & Ret & Rest)],Which as[(F' & P)|(Z' & P)];try contradiction.
- subst p.
pose proof Parked as(_ & ev & r & par & pr & tag & m & (_ & _ & (empty & Empty) & _) & _).
pose proof Target as(_ & _ & _ & Fr & _ & _ & _ & _ & _ & Act & _).
assert(Me:mapped sn)by(change(mapped(state_frame sn));rewrite Frame;exact M).
assert(Ae:active_child sn child)by(change(active_child(state_frame sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))
by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
destruct(deposit_outcome head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en sn mid child message empty (proj1 M) Me
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_ & Protect & _)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].

exact(failed_creation_band before en mid x v o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest
M Mm Gm Replay (recovery_from_frame en sn mid child Frame Protect) Parked Target High (eq_trans Eq Shift)
(path_mapped _ _ _ _ M Seen) Name Run Flow Pl Bo Outer KeyEnd EndBuf Im).
- destruct(Cache sn mid Frame Pre Ret)as(_ & Grow & Reduce & Prefix).
destruct Rest as(Live & Setter & Words).
pose proof Prefix as(ws & item & Old & _ & _ & New).
pose proof(creation_success_parent start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches (ex_intro _ ws(ex_intro _ item(conj Old(proj1 New)))) M Mm Gm Setter Parked Target High Words Grow
(eq_trans Eq Shift)(saved_exit_frame en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_ & _ & _ & _ & Bottom & Room & Ahead & Fr & Gap & _).
subst p.
refine(creation_success_band head x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
(path_mapped _ _ _ _ M Seen) Fr ltac:(lia) Gap ltac:(lia) Name Pl Bo Ready Run Flow Outer KeyEnd EndBuf _).
exact(switch_band head mid x _ _ _ _ _ _ _ _ _ parent prev (eq_trans Eq Shift) Outer KeyEnd EndBuf Im).
} }
enough(BothEnd:I last)by exact(band_state_frame head last z _ _ _ _ _ _ _ _ _ (eq_sym End) BothEnd).
change(evaluate(Seq dispatch_before_release cleanup_release,u)=(Some result,last))in Dispatch;
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Body).
+ exact(Arms last _ Body (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Body Mu)as Mt.
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
exact(protected_release head bs tx msg fence first tab log buf _ Outer KeyEnd EndBuf t last parent _
Mt ParentFrame Ev Dispatch (Arms t None Body(or_introl eq_refl))).
Qed.
End Qz2cca.

Module Qz2ccb.
Import Qz8e9 Qz927.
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
Import Qz21de Qz266b Qz2671 Qz2b84 Qz2674 Qz2b87 Qz2338 Qz2bbd Qz2b86 Qz25e6 Qz2bbb Qz1736 Qz21ae Qz21ad Qz182c Qz2515 Qz184b Qz2ba6 Qz21f7 Qz1f39 Qz21a8 Qz266d Qzd4 Qz3 Qz450 Qz44f Qz1b3 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz46c Qz1597 Qz22eb Qz2cca Qz2c4f Qz2ab3 Qz8f2 Qzd65 Qzd62 Qz1 Qz325 Qz464 Qz1bc Qz467 Qz2540 Qz21f7 Qz293d Qz8b7.
Definition band_deposit (start sys head:S) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:Prop:=
let I:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf in
forall x en child rec parent prev message rest,
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start x ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en ->
return_parent x en child rec parent prev (n2w 2) message rest ->
reached (function_body guestFn_process_unchecked_system_transaction) sys Qz325.finish_body en ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->bank_excludes_record en child rec ->
mapped en ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en ->
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
forall sn post,reached Qz325.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,post) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post ->
I en ->I post.
Theorem finish_creation_band input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys frame_finish_select mid ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
state_frame mid=state_frame(dec_clock x) ->clock mid<=clock x ->
G mid ->beacon_live bs pl rows n bo arr tx log buf address msg fence first lo mid ->
storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
readable_launcher bs tx msg fence first mid ->suspended_clear mid msg ->
log_packet_head mid bs pl rows n bo arr tx log buf address msg fence first lo ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_deposit start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->
let I:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) tab log buf in
forall y ep en z result,evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select mid child_arm ep ->
evaluate(child_arm,ep)=(None,y) ->state_frame en=state_frame ep ->reached child_arm ep Qz325.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->gas_cell en ptr 16=panSem.Word(n2w 2) ->I en ->I z.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs Outer KeyEnd EndBuf Deposit I
y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two Ien.
pose proof(path_mapped _ _ _ _ Mstart (reached_trans _ _ _ _ _ _ Sys Path))as Mm.
change(state_frame mid=state_frame x)in X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite <-X;exact Mm).
pose proof(readable_same bs tx msg fence first mid x (eq_sym X) Rmid)as Ready.
pose proof(suspended_same mid x msg (eq_sym X) Clear)as Safe.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x (eq_sym X) Gmid)
(storage_layout_frame start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (eq_sym X) Cmid) Bx
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo mid (dec_clock x) (eq_sym X) Logs)
Fit Before After Low Addr X Epi Test Same)as(M & Ge & Ce & H & R & Cache & _).
pose proof Bx as(Sep & Bank & Joint).
destruct(selected_parent start x ep en Bank Test Same H)as(child & rec & parent & prev & kind & message & rest & Target).
pose proof Target as(Chain & Link & _ & _ & _ & _ & _ & _ & _ & _ & Cur & _ & _ & Tag & _).
rewrite Cur in Ptr;injection Ptr as <-;rewrite Tag in Two;injection Two as ->.
pose proof(cleanup_parked start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(cleanup_parent_live start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en child rec parent prev (n2w 2) message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(call_records_trans x mid en tx msg (call_records_frame x mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:gas_cell x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(creation_matches x (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws & item & L0 & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base).
exists prior;split;[now exists rn,L0|exact Base]. }
destruct(deposit_head x en (set_clock k s0) bs tx msg fence first child rec parent prev message rest
(proj1(proj2 Bx)) H Calls R (proj1 Ready child (proj1 Chain)) Matched Target)as(Loc & Match0 & Ex).
refine(select_creation_band input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl (reached_trans _ _ _ _ _ _ Sys Here) Flow _ _ Outer KeyEnd EndBuf (Deposit x en child rec parent prev message rest Bx Parked Target Here Loc Match0 Ex M Ge Live Ce) Ien).
{ intros sn post Frame Pre Ret.
destruct(deposit_head x en (set_clock k s0) bs tx msg fence first child rec parent prev message rest
(proj1(proj2 Bx)) H Calls R (proj1 Ready child (proj1 Chain)) Matched Target)as(LocS & MatchS & ExS).
exact(returned_cache kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Mstart (declaration_base guestAst _ s0 D) Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(creation_handoff input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Mstart (declaration_base guestAst _ s0 D) Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK
(proj1(proj2 Bx)) H Calls R (proj1 Ready child (proj1 Chain)) Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End Qz2ccb.

Module Qz2ccc.
Import Qz8e9 Qz927.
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
Import Qz21de Qz266b Qz2671 Qz2b84 Qz2674 Qz2b87 Qz2338 Qz2bbd Qz2b86 Qz25e6 Qz2bbb Qz1736 Qz21ae Qz21ad Qz182c Qz2515 Qz184b Qz2ba6 Qz21f7 Qz1f39 Qz21a8 Qz266d Qzd4 Qz3 Qz450 Qz44f Qz1b3 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz46c Qz1597 Qz22eb Qz2cca Qz2c4f Qz2ab3 Qz8f2 Qzd65 Qzd62 Qz1 Qz325 Qz464 Qz1bc Qz467 Qz2540 Qz21f7 Qz293d Qz8b7.
Import Qz2ccb Qz2cc7 Qz19ce.
Theorem finish_band_at_iteration input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
G x ->beacon_live bs pl rows n bo arr tx log buf address msg fence first lo x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
readable_launcher bs tx msg fence first x ->suspended_clear x msg ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_deposit start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->
band_creation_body head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Gx L Cx Bx Rx Clear Logs Outer KeyEnd EndBuf Deposit
mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien (ptr & Cur & Tag).
assert(Cut:clock mid<=clock x)by(pose proof(reached_clock _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
exact(finish_creation_band input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab
D Mstart Sys (reached_trans _ _ _ _ _ _ Path Site) Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Frame Cut
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame L)
(storage_layout_frame start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Cx) Bx
(readable_same bs tx msg fence first x mid Frame Rx)
(suspended_same x mid msg Frame Clear)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame Logs)
Outer KeyEnd EndBuf Deposit fin ep en z result Epi Test At Arm Same Visit Flow Eval ptr Cur Tag Ien).
Qed.
End Qz2ccc.

Module Qz2ccd.
Import Qz44f Qz1824.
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
Import Qz662 Qz21de Qz25c6 Qz25c7 Qz25b9 Qz1736 Qz182c Qz2127 Qz184b Qz2680 Qz25bc Qz25c9 Qz8b7 Qzd4 Qz3 Qz1 Qz19d2 Qz1386 Qzd52 Qz41a Qz18 Qz2ac Qz81 Qz8b8 Qz54 Qze3 Qzf0d Qz5 Qz670 Qz1e85 Qzddd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz4a Qz2c4f Qz2ab3 Qz2c4d Qz8f2 Qzd65 Qzd62.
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

Theorem hash_entry_tx (s t:state 64 F)ptr len key st pad frontier ret:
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
epilogue_protected s en /\setter_band s en pl tx /\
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
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj (fun q L (U:w2n q+8<=w2n tx)=>Band q L ltac:(lia))(conj Updates End))))))))))))))).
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

Context (outer:word 64)(Seed:outer_seed head bs outer)(KeyEnd:w2n(block_key_address bs)+64<=w2n log)(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let Q:=(fun x y:state 64 F=>band_frame x y bs outer log buf).
Let B:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) outer log buf.
Lemma setter_tx_to_band x y:
setter_band x y pl tx ->Q x y.
Proof.
intros R a W;apply R;destruct Seed as(_ & _ & Bt0 & Tk);destruct W as[H|[->| ->]];
try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
Theorem setter_protected_rule (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->B s ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->B x ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\Q x y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->B x ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\Q x y) ->
Step s t /\B t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Bs0 Publish Account.
destruct(hash_entry_tx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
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
exact(conj(setter_advance head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(band_frame_trans _ _ _ _ _ _ _ X Y)). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- intros a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Here:forall x,I x ->B x).
{ intros x (((_ & _ & _ & Pass & _) & _) & W);destruct Bs0 as(Rt & BW).
exact(conj(Pass _ Rt)(band_frame_trans _ _ _ _ _ _ _ BW W)). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates (conj Initial(setter_tx_to_band _ _ Preserved))).
- intros x (((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ apply setter_tx_to_band;intros q _ Bound;apply(table_older_words _ _ _ _ Frame).
destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as PtrHeap.
rewrite (heap_fold x h p H PtrHeap);lia.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Publish x y v tab desc hp Site Mx (proj1 Px) (Here x Px) Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Account b x y v hp Which Site Mx (proj1 Px) (Here x Px) (Inh key Key) Body Ty)). }
pose proof(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)as Last;exact(conj(proj1(proj1 Last))(Here t Last)).
Qed.

End Rule.
End Qz2ccd.

Module Qz2cce.
Import Qz8e9 Qz927.
Import Qz44f Qz1824.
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
Import Qz662 Qz229a Qz1736 Qz182c Qz2686 Qz25cc Qz2680 Qz2687 Qz25b6 Qz25bc Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qzde Qz1ebf Qzd52 Qz41a Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qze3 Qzf0d Qz5 Qz670 Qz1e Qz1631.
Import Qz2ccd Qz2c53 Qz2c54 Qz2c4f Qz2ab3 Qz2c50 Qz2c4d Qz8f2 Qzd65 Qzd62 Qz1c5b Qz2244 Qz1848 Qz12bc Qze97.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_band_protected outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let B:=band_state head bs tx msg fence first region outer log buf in
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
mapped x ->Progress s x hash ->B x ->setter_child x child rec bs tx msg ->
(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\band_frame x y bs outer log buf) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->B x ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\band_frame x y bs outer log buf) ->
Step s t /\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->setter_child x child rec bs tx msg).
{ intros x h ((_ & _ & Safe & _ & _ & Replay) & _);exact(setter_child_frame s x child rec bs tx msg Fr Safe Replay Child). }
refine(setter_protected_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor outer Seed KeyEnd Hi Bt s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body (N.le_trans _ _ _ Time End) B0 _ _).
- intros x y v tab desc h Hit Mx Px Bx.
exact(Publish x y v tab desc h (reached_trans _ _ _ _ _ _ Path Hit) Mx Px Bx (Keep x h Px)).
- intros b x y v h Which Hit Mx Px Bx Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Bx Cx Key Run Ty)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(created_key_keep s x bs tx msg fence first key Pass K)]. }
split;[exact(proj1(readable_setter_get_account input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run))|].
pose proof(runtime_tables_with_packet x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop (proj1(proj1 Gx)))as RM.
destruct Bx as(Rt & W);pose proof(band_outer _ _ _ _ _ _ Seed W)as Ox.
assert(SB:w2n sponge_frontier<=w2n bs)by lia.
destruct Ready as[LowKey|Held].
+ destruct Reads as(Cache & Idx & _).
assert(Mode:lookup_key x bs tx key).
{ destruct LowKey as[L|H];[exact(paid_low_key x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first key (conj RM(conj Cache Idx)) L)|now left]. }
destruct(key_facts_of_lookup x bs tx key Idx Mode)as(Kp & Kb).
exact(proj2(account_band input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (reached_trans _ _ _ _ _ _ Sys Site) U P Run Ty RM SB key Kp Kb Key Rt Ox KeyEnd Hi Bt)).
+ destruct(created_key_reads x bs tx msg fence first key Held (proj1(proj2 Reads)))as(Tk & Bk).
exact(proj2(resident_account_band input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (reached_trans _ _ _ _ _ _ Sys Site) U P Run Ty RM SB key Tk Bk Key Rt Ox KeyEnd Hi Bt)).
Qed.
End Qz2cce.

Module Qz2ccf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz1736 Qz1849 Qz8b7 Qzd4 Qz3 Qz1 Qzd52 Qz18 Qz2ac Qz81 Qz54 Qzed2 Qzdd3 Qz11ab Qz12cb Qz5 Qz670 Qz10bf Qzc08 Qz1e Qz159 Qzeed Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1837 Qz2ab3 Qz2c4d Qz1edc Qz129f Qz8f2 Qz4a.
Theorem owner_journal_band {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first (packet:word 64) address off tab key value ret outer:
let builder:=BuilderKeyBuffer buf in
mapped start ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In off [16;48;64] ->gas_cell s tx off=Word tab ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1e.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->outer_seed s bs outer ->88<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_frame s t bs outer log buf.
Proof.
intros builder Ms (prior & (rn & L & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & Cv) & _)
Before After Field Slot T K V At Run Fields (_ & _ & Bt & Tk) Low KeyEnd EndBuf.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1e.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)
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

assert(Above:w2n tx+72<=w2n(table_address r)).
{ rewrite Addr;destruct(journal_mutable_spec off ltac:(cbn in Field|-*;tauto))as(spec & Tin & _ & Eq);subst off.
exact(Fields spec _ Tin Slot). }
set(X:=fun (b:word 64)n=>b=bs /\n=w2n tx-w2n bs).
assert(Sep:apart_from X r).
{ intros b len0 c k [-> ->] Seg;pose proof(reusable_segment_above_address s hp r c k Ready Seg).
unfold segment_apart;lia. }
intros a W.
assert(Bounds:w2n bs<=w2n a /\w2n a+8<=w2n tx /\(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a)).
{ destruct W as[Hq|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(separated_row_set_word en fin next r key value rv a (proj1 Rs) Hen (proj2 Span) Me Te Ke Ve Ev).
exists bs,(w2n tx-w2n bs).
refine(conj Low (conj _ (conj _ (conj (proj1(apart_as_segments _ r)Sep _ _ (conj eq_refl eq_refl)) _))));
unfold contained_word;lia.
- apply Jf;lia.
Qed.
End Qz2ccf.

Module Qz2cd0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e46 Qz8c3 Qzd65 Qz25d9 Qz1736 Qz182c Qz1849 Qz2680 Qz8b7 Qzd4 Qz3 Qz1 Qz16a Qz1386 Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz54 Qzed2 Qze9a Qz1c36 Qz11ab Qz12cb Qz5 Qz670 Qz10bf Qzc08 Qz1e Qz8f2 Qz1522 Qz6ac Qz6a5 Qz159 Qzd60 Qz8c5 Qzeed Qzebc.
Import Qz2ab3 Qz2c4d Qz1edc Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_buffer_protected (root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
band_frame s t bs root log buf.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) PL After Bo Arr Floor (Lo & Hi) Gap Key Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BaseTx & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(storage_key_range s t (block_key_address bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
intros (_ & _ & Bt & Tk) KeyEnd EndBuf Base a Aw;apply W.
destruct Aw as[A|[->| ->]];try rewrite frame_slot_offset by lia;lia.
Qed.
Theorem clear_mark_protected (root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
band_frame s t bs root log buf.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) After Order K Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BaseTx & TF & FM & Top & Fit & _ & Ts & _ & Tx & _).
set(builder:=BuilderKeyBuffer buf).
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
intros (_ & _ & Bt & Tk) Gap EndBuf Base a Aw.
pose proof(proj2(proj1(proj2 Gs))spec (table_address item) Member (proj2 Slot))as Up.
assert(Above:w2n tx<=w2n(table_address r))by(rewrite Addr;lia).
set(X:=fun (b:word 64)n=>b=bs /\n=w2n tx-w2n bs).
assert(Sep:apart_from X r).
{ intros b len c k [-> ->] Seg;pose proof(reusable_segment_above_address s hp r c k Ready Seg).
unfold segment_apart;lia. }
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(separated_row_set_word en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists bs,(w2n tx-w2n bs).
subst key;destruct Order as(Lo & Hi).
refine(conj Base(conj _ (conj _ (conj (proj1(apart_as_segments _ r)Sep _ _ (conj eq_refl eq_refl)) _))));[lia|lia|].
unfold contained_word;destruct Aw as[A|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem clear_delete_protected (root:word 64) {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 32=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached Qz1e.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
band_frame s t bs root log buf.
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
pose proof Lay as(H & Al & Lim & BaseTx & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _ & Bounds).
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
destruct(returning_jdel_writer_frame Qz1e.entry_call start s t hp log (table_address outer) key rn ret M H Lim FitLog J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
{ intros _ _ _ _ q _;now rewrite(f_equal fst Same:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
assert(Rs:truncate_row en next outer).
{ apply(truncate_row_raise_bound en hp next outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(row_segments_below s hp outer b len Tr Seg).
pose proof(journal_before_linked_row s hp log outer Tr LogO log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L (table_address outer)
Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
assert(r=outer)by(exact(reusable_address_unique s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(runtime_delete_writes en fin outer next rv (proj1 Rs)(proj1 Me)Te Ev)as W.
intros (_ & _ & Bt & Tk) KeyEnd EndBuf Base a A.
assert(BoundsA:w2n a+8<=w2n tx /\(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a)).
{ destruct A as[In0|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(reusable_segment_above_address s hp outer c k Ready Hit).
unfold contained_word in Aw;lia.
- apply Jf;lia.
Qed.
End Qz2cd0.

Module Qz2cd1.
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
Import Qz2cd0 Qz2ab3 Qz2c4d.
Import Qz8c3 Qz2681 Qz25d7 Qz25dd Qz25d4 Qz25da Qz25d5 Qz25bd Qz1736 Qz182c Qz2680 Qz25bc Qzd4 Qz3 Qz1 Qzd52 Qz18 Qzdf7 Qz81 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear := (function_body guestFn_destroy_storage).

Theorem clear_protected_effects (root:word 64) input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Write:=fun x y=>Step x y /\gas_cell y tx 32=gas_cell x tx 32 /\band_frame x y bs root log buf in
mapped start ->mapped s ->reached Qz1e.entry_call start clear s ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->storage_key_order bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
outer_seed head bs root ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
Step s t /\band_frame s t bs root log buf.
Proof.
intros D start G Live Step Write Map M Site Gs Ls PL Before After Output Array Floor Order Body Seed KeyEnd EndBuf Base.
assert(Buf:forall x y v,mapped x ->G x ->Live x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,x)=(Some(panSem.Return v),y) ->
w2n(block_key_address bs)+64<=w2n log ->Write x y).
{ intros x y v Mx Gx Lx Key Run Gap.
destruct(clear_buffer head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap Key Run)as(A & B & _).
exact(conj A(conj B(clear_buffer_protected root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap Key Run Seed KeyEnd EndBuf Base))). }
assert(Mark:forall x y,mapped x ->G x ->Live x ->has_word x(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",x)=(None,y) ->Write x y).

{ intros x y Mx Gx Lx K Run.
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(A & B & _).
exact(conj A(conj B(clear_mark_protected root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run Seed KeyEnd EndBuf Base))). }
assert(Delete:forall x y v tab key,reached Qz1e.entry_call start(function_body guestFn_jdel)x ->
mapped x ->G x ->Live x ->gas_cell x tx 32=Word tab ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->
evaluate(function_body guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y).
{ intros x y v tab key Hit Mx Gx Lx Slot T K Run.
destruct(clear_delete start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run)as(A & B & _).
exact(conj A(conj B(clear_delete_protected root start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run Seed KeyEnd EndBuf Base))). }
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(clear_storage_key input ctxt s0 k s clear s bs tx log D Site (reached_root _ _) Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(fun a C=>eq_trans(Wy a C)(Wx a C)))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia) x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros a C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Buf x y v Mx Gx Lx K Run Gap))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx (eq_trans Eq Sl) T K Run))).
- exact(Lift s M(conj(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl (fun _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End Qz2cd1.

Module Qz2cd2.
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
Import Qz25bd Qz1736 Qz182c Qz2680 Qz25bc Qz8b7 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qzd52 Qz18 Qz2ac Qz81 Qz54 Qz55 Qz1eb5 Qz5.
Import Qz2c4d.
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

Theorem commit_protected_effects (outer:word 64) (s t:state 64 F) key ret:
mapped s ->G s ->Live s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->band_frame s x bs outer log buf ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\band_frame x y bs outer log buf) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\band_frame x y bs outer log buf) ->
Step s t /\band_frame s t bs outer log buf.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\band_frame s y bs outer log buf).
assert(Lift:forall x,mapped x ->Step s x ->band_frame s x bs outer log buf ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|intros a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx a C)].
exact(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\band_frame x y bs outer log buf ->P(state_frame y)).
{ intros (Sy & Wy).
pose proof(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(mapped_preserved _ _ _ _ Eval Mx)St (fun a C=>eq_trans(Wy a C)(Wx a C))). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros a C;now rewrite(f_equal fst E:memory y=memory s)];exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qz2cd2.

Module Qz2cd3.
Import Qz8e9 Qz927.
Import Qz44f Qz1824.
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
Import Qz25d2 Qz2682 Qz2683 Qz229a Qz25bf Qz25c1 Qz1736 Qz2684 Qz25b5 Qz182c Qz2680 Qz2688 Qz25b6 Qz25bc Qz252d Qz3 Qz1 Qz44f Qzde Qz1ebf Qzd52 Qz41a Qz18 Qzdf7 Qz5d5 Qz81 Qz11c8 Qze3 Qz5 Qz1e Qz1631.
Import Qz2cce Qz2c4f Qz2ab3 Qz2c50 Qz2c4d Qz8f2 Qzd65 Qzd62 Qz8b7 Qz2ccf Qz2cd1 Qz2cd2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_band_complete_protected outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let B:=band_state head bs tx msg fence first region outer log buf in
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->88<=w2n bs ->
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
Step s t /\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Base Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(setter_band_protected outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ _).
{ intros x y v tab desc hash Site Mx ((Gx & Lx & _) & Hash) Bx _ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(hash_publication start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(hash_history start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|exact(owner_journal_band start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v outer
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run (proj2(proj1(proj2 Gx))) (band_outer _ _ _ _ _ _ Seed (proj2 Bx)) Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
}
intros en fin rv hash Site Me ((Ge & Le & _ & ToEntry & _) & _) Ben Ce Ke Run _.
assert(Keep:forall x,Step en x ->setter_child x child rec bs tx msg).
{ intros x (_ & _ & Safe & _ & _ & Replay);exact(setter_child_frame en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_protected_effects head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) outer en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Wx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(created_key_keep en x bs tx msg fence first key ToJournal
(created_key_keep s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval)as(Safe & Replay & Preserved).
split;[|exact(owner_journal_band start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v outer
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval (proj2(proj1(proj2 Gx))) (band_outer _ _ _ _ _ _ (band_outer _ _ _ _ _ _ Seed (proj2 Ben)) Wx) Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
exact(clear_protected_effects outer input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Map Mx (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site Hit)) Gx Lx PL Before After Output Array Floor Order Eval Seed KeyEnd Bt Base).
Qed.
End Qz2cd3.

Module Qz2cd4.
Import Qz8e9 Qz927.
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
Import Qz229a Qz25e0 Qz2544 Qz1736 Qz182c Qz22eb Qz2344 Qz2680 Qz2689 Qz25b6 Qz25df Qzd4 Qz3 Qz325 Qz44f Qzde Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qz11c8 Qze3 Qz5 Qz1e Qz159 Qzddd Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2cd3 Qz2c4f Qz2c55 Qz2c4d Qz2ab3 Qz2c50 Qz8f2 Qzd65 Qzd62 Qz8b7 Qz4a.
Theorem deposit_protected outer input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let B:=band_state head bs tx msg fence first (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop) outer log buf in
outer_seed head bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B en ->88<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->setter_child en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->

returned_deposit s en mid child message ->
B mid.
Proof.
intros D start G Live main B Seed KeyEnd Hi Bt B0 Low Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Ret.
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

assert(Bx:B x).
{ destruct B0 as(Rt & W);split;[exact(Res _ Rt)|].
intros q A0;rewrite <-(W q A0);apply(table_older_words _ _ _ _ Heap).
destruct(proj1(proj1 Ge))as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Heap)as H0.
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct Seed as(_ & _ & Bt0 & Tk);destruct A0 as[Inside|[->| ->]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia. }
destruct(setter_band_complete_protected outer input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
sponge_state_address sponge_pad_address sponge_frontier rv D Seed KeyEnd Hi Bt Bx Low Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body)as(_ & By).
refine(band_low head y mid bs tx msg fence first _ outer log buf Seed ltac:(lia) Bt Dom Byte _ _ By).
- intros;now rewrite(f_equal snd Back:globals mid=globals y).
- intros;now rewrite(f_equal fst Back:memory mid=memory y).
Qed.
End Qz2cd4.

Module Qz2cd5.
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
Import Qz21de Qz233e Qz233f Qz233b Qz2341 Qz1736 Qz182c Qz182f Qz184b Qz8b7 Qzd4 Qz3 Qz1 Qz1e83 Qz2340 Qz499 Qz493 Qz167f Qz1729 Qz4a Qzde Qz8b1 Qz2dd Qzd52 Qz1ba Qz18 Qz54 Qz11fb Qz5 Qz159 Qz173 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2c55 Qz2c4f Qz2c50 Qz2cbc Qz2ab3 Qz2342 Qz1833 Qz2c4d Qz8f2 Qzd65 Qzd62 Qz2c4e Qzf0d.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Context (tab:word 64)(Seed:outer_seed head bs tab)(Bs:88<=w2n bs)(Key:w2n(block_key_address bs)+64<=w2n log)
(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Lemma band_recovery (s t:state 64 F) child:
frame_record child ->recovery_change s t child ->I s ->I t.
Proof.
intros Fr C B0;pose proof C as(Keys & D & B & _).
refine(band_low head s t bs tx msg fence first region tab log buf Seed ltac:(lia) Bt D B _ (recovery_low s t child Fr C) B0).
intros;now rewrite Keys.
Qed.
Lemma band_replay (s t:state 64 F):
w2n msg+176<=w2n packet ->G s ->Live s ->preserves_reservations s t bs tx msg fence first ->group_pass s t log ->I s ->I t.
Proof.
intros Fit Gs Ls Pres Pass (Rm & Km).
pose proof(band_outer _ _ _ _ _ _ Seed Km)as Em.
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Gap & _);lia).
pose proof(journal_band_frame s t bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96) _ tab buf
Ls (proj2(proj1(proj2 Gs))) Order Bs ltac:(lia) Hi Bt Em Rm Pass)as K.
exact(conj(Pres _ Rm)(band_frame_trans _ _ _ _ _ _ _ Km K)).
Qed.
Theorem caught_deposit_band(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
I s ->I t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Is.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(recovery_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(recovery_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
destruct(handler_replay_path h u Mh Restore)as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }

exact(band_recovery u t child Fr Change (band_replay h u Fit Gh Lh Pres Pass (band_recovery s h child Fr Fee Is))).
Qed.
End Handler.
End Qz2cd5.

Module Qz2cd6.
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
Import Qz21de Qz2342 Qz2542 Qz2543 Qz1736 Qz182c Qz2343 Qz182f Qz184b Qz8b7 Qzd4 Qz3 Qz1 Qz467 Qz325 Qz4a Qzde Qz8b1 Qzd52 Qz18 Qz81 Qz54 Qzf0d Qz5 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Definition returned_deposit {F}(s en mid:state 64 F) child message:Prop:=
gas_cell en child 160=panSem.Word(n2w 0) /\
exists d done rv,reached finish_body s(function_body guestFn_create_finish)d /\
has_word d(strlit "child")child /\has_word d(strlit "msg")message /\state_frame d=state_frame en /\
evaluate(function_body guestFn_create_finish,d)=(Some(panSem.Return rv),done) /\state_frame mid=state_frame done.

Import Qz2cd5 Qz2c4f Qz2ccb Qz2ab3 Qz8f2 Qzd65 Qzd62.
Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).


Context (tab:word 64)(Seed:outer_seed head bs tab)(Bs:88<=w2n bs)(Key:w2n(block_key_address bs)+64<=w2n log)
(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Theorem deposit_outcome_band (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
I en ->returned_deposit s en mid child message \/I mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Ien.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(creation_failed_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as((Gm & Pres) & (High & Keys & _) & Replay & Records & Pass).
exact(band_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt
en mid Fit Ge Le Pres Pass Ien). }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_deposit_band head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt
en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Ien).
Qed.
End Prefix.
End Qz2cd6.

Module Qz2cd7.
Import Qz8e9 Qz927.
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
Import Qz1597 Qz1c09 Qz1f0d Qz1c13 Qz268a Qz29eb Qz25e1 Qz2544 Qz1f38 Qz1736 Qz20f7 Qz182c Qz2540 Qz200d Qz22eb Qz184b Qz21f7 Qz25b6 Qz252d Qz1f31 Qz1f39 Qz8b7 Qzd4 Qz3 Qz17c Qz467 Qz325 Qz44f Qz8b1 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz889 Qz1631.
Import Qz3ab.
Import Qz29ed Qz184e.
Import Qz29f5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2cd4 Qz2ccb Qz2cd6 Qz2c4f Qz2ab3 Qz8f2.
Theorem band_deposit_complete input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
outer_seed head bs tab ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
w2n msg+176<=w2n packet ->w2n tx+72<=w2n address ->
band_deposit start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab.
Proof.
intros D start G Live main Map Base Sys Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Seed Bs KeyEnd Hi Bt Fit Addr
before s child rec parent prev message rest Bx
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
Path Loc Msg _ M Gs Ls _ en mid Site Frame K Ch Ms Pre Gm Is.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)as Le.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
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

pose proof(band_state_frame head s en _ _ _ _ _ _ _ _ _ Frame Is)as Ie.
pose proof Stack as(_ & _ & (empty & Empty) & _).
assert(Ae:active_child en child)by(unfold active_child;now rewrite Gl).
destruct(deposit_outcome_band head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs KeyEnd Hi Bt
s en mid child message empty (proj1 M) Me Ge Le Fit Before After ltac:(lia) Addr Fc Ae ltac:(now rewrite Gl)
Site K Ch Ms Pre Ie)as[Ret|Done];[|exact Done].
exact(deposit_protected tab input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message
D Seed KeyEnd Hi Bt Ie Bs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi Ret).
Qed.
End Qz2cd7.

Module Qz2cd8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2366 Qz21bc Qz2193 Qz1c09 Qz21de Qz20c3 Qz21bf Qz2617 Qz2638 Qz181e Qz21ae Qz21ab Qz2593 Qz21ad Qz235a Qz2092 Qz1bf4 Qz2060 Qz205f Qz2228 Qz21a1 Qz24d7 Qz2587 Qz2515 Qz25f1 Qz2599 Qz2539 Qz25a7 Qz259b Qz25a4 Qz21e9 Qz259f Qz2557 Qz22e5 Qz259d Qz2555 Qz22d6 Qz255b Qz1f39 Qz21a8 Qz266e Qz246f Qz1f4d Qz8b7 Qzd4 Qz3 Qz450 Qz138d Qz3c9 Qz1893 Qz189e Qz189f Qz44f Qzd7b Qz1a9 Qz4a Qz1b3 Qz1b0 Qz8b1 Qz23 Qz1aac Qzd52 Qz133e Qz1aff Qz1b51 Qz18 Qz2c Qz136c Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.

Import Qz2c56 Qz2c5f Qz2c4f Qz2ab3 Qz8f2 Qz31b.
Import ListNotations.
Theorem band_self_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record s tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
unfold active_child in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
intros Seed KeyGap LogBuf EndBuf Old.
exact(band_self_dispatch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo L0 head region tab buf
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Old LiveRows Fetch Call).
Qed.

Theorem band_without_self input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record x tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->
outer_seed head bs tab ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_pending [71;93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf ->
band_pending [93;160;161;162;163;164] head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Seed KeyGap LogBuf EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.eq_dec (w2n op) 71)as[Hit|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros [E|Bad];[congruence|contradiction]. }
assert(Eq:state_frame en=state_frame x)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Site)as Clock.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(band_self_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor _ Before After
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Seed KeyGap LogBuf EndBuf Ia).
change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
Qed.
End Qz2cd8.

Module Qz2cd9.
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
Import Qz5 Qz4a Qzd4 Qzde Qz134d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1364.
Import Qz1981 Qz1376.
Import Qz1f46 Qzf0d Qzc08 Qz1044 Qz1353 Qze97.
Import Qz1f47 Qz20ae Qz18c6 Qz1323 Qz1321 Qzc0c Qzf21 Qz12fe Qz1305 Qzef6 Qzf0c Qz1343 Qzeed Qzed2 Qzd65 Qz670 Qz6a5 Qz1 Qzebc Qz6f5.
Import ListNotations.

Import BBCopy Qz1ef9 Qz1c09 Qz1682 Qz20b0 Qz20fa Qz20ae Qz20fc Qz20ad Qz20b4 Qz20f8 Qz20f7 Qz1f39 Qz8b7 Qz3 Qz17c Qzd7b Qz1a9 Qzd52 Qz1321 Qz18 Qz1da Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz159.

Import Qz8f2 Qz1983 Qz1784 Qz2c4f Qz2c50 Qz2c4d Qz2c4e Qz2ab3 Qz189f Qz20b2.

Lemma band_log_storage {F}(s:state 64 F)ev rec l bs tx msg fence first hp region:
full_packet s ev rec ->gas_cell s ev 88=panSem.Word l ->
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first region ->heap_ptr_at s hp ->
frame_log_storage s ev l hp (fun a=>w2n a+8<=w2n tx \/frozen_lookup s hp bs tx msg region a).
Proof.
intros(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l0 & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & _) & _) L Res Lay Hs.
rewrite L in Slot;injection Slot as <-.
pose proof(frozen_lookup_below s hp bs tx msg fence first region Lay Hs)as Below.
pose proof Lay as(h0 & os & fs & wm & Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & _).
unfold heap_ptr_at in Hp,Hs;rewrite Hs in Hp;injection Hp as <-.
change(w2n hp<=scratchStart)in Hi.
exists data,count,cap;split;[exact Hs|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;assert(B:w2n a+8<=w2n hp)by(destruct A as[LowA|Look];[lia|exact(Below a Look)]).
split;[exact B|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above & owns & Rt & O).
destruct A as[LowA|(old & fresh & warm & L1 & L2 & L3 & Gr & A)];[lia|].
destruct(reserved_lookup_apart s bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.

Theorem band_log_step start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab:
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n(block_key_address bs)+64<=w2n tx ->
log_ready s bs tx msg fence first ->outer_seed head bs tab ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first owns tab log buf s ->
band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready Seed EndBuf (Group & Old).
pose proof Group as(hp & os & fs & wm & H & _ & _ & Bt & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(band_log_storage s ev rec l bs tx msg fence first hp _
(proj1(proj1(proj2 X))) (proj2(proj2(proj2 X))) (Ready ev E) Group H)as Storage.
destruct(copy_cells s ev Buf Arena (Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
- apply(reserved_tables_across_layout_frame s t bs tx msg fence first hp top _ Group H Pt Al Span Bs Ts Dom Byte).
intros o f w O F0 W G a A;apply Keep;right;exists o,f,w;auto.
- apply(band_frame_trans head s t bs tab log buf Old).
intros a A;apply Keep;left.
destruct Seed as(_ & _ & BaseTab & Key).
destruct A as[Inside|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.

Import Qz22d7 Qz2c5f Qz1b3 Qz1b0 Qz54.
Lemma band_without_logs start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n(block_key_address bs)+64<=w2n tx ->
log_ready x bs tx msg fence first ->outer_seed head bs tab ->w2n buf<=w2n tx ->
band_pending [93;160;161;162;163;164] head x y bs tx msg fence first owns tab log buf ->
band_pending [93] head x y bs tx msg fence first owns tab log buf.
Proof.
intros main M Base U P Root Path At Time Funding Low Ready Seed EndBuf (Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.le_gt_cases 160 (w2n op))as[L|L];[destruct(N.le_gt_cases (w2n op) 164)as[R|R]|].
- assert(Rdy:log_ready en bs tx msg fence first).
{ intros ev E l data cap Slot Data Cap Small LowD.
destruct(Ready ev E l data cap Slot Data Cap Small LowD)as(Away & region & Rt & O).
split;[exact Away|exists region;split;[exact(beacon_runtime_frame_only x en bs tx msg fence first region eq_refl Rt)|exact O]]. }
exact(band_log_step start sys head en u lower (w2n op) bs pl rows n bo arr tx log buf address msg fence first lo owns tab
M Base U P Root Path (reached_trans _ _ _ _ _ _ At Site) Time Funding (conj L R) Fetch Call Low Rdy Seed EndBuf Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn [List.In] in Other |- *;intuition lia) Call End Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn [List.In] in Other |- *;intuition lia) Call End Ia).
Qed.
End Qz2cd9.

Module Qz2cda.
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
Import Qzd65 Qz2c50 Qz2cbc Qz2c4e Qz1c09 Qz1736 Qz2ab3 Qz182c Qz2c4d Qz182f Qz184b Qz2761 Qz8b7 Qzd4 Qzd62 Qz1b3 Qz1b4 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz54 Qzed2 Qzd66 Qz2e4 Qzf0d Qz5 Qzc08 Qz8f2 Qz1778 Qz1779 Qz10e4.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition cache_safe_row {F}(last:state 64 F) row:=
forall ws item,live_cache last ws item ->apart_from(instance_segments row)item.
Lemma band_final_rows {F}(s t:state 64 F)bs tx msg fence first owns buf:
runtime_tables_owning s bs tx msg fence first(band_owns owns bs buf) ->
memory t=memory s ->rows_at_base t bs(band_end buf).
Proof.
intros(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & _ & _ & G & _)
Mem hp items B Ready q I b n Seg.
destruct(aligned_rows s t bs _ _ _ (fun _ _=>ltac:(unfold gas_cell;now rewrite Mem)) B O q I)as(r & Ir & E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R & Apart).
assert(r=q).
{ rewrite <-(read_reusable_instance s h r R),<-(read_reusable_instance t hp q(fresh_instance_is_reusable t hp q(Ready q I))),E.
unfold read_table_instance,read_table_word,gas_cell;now rewrite Mem. }
subst r;exact(Apart _ _ b n (or_intror(conj eq_refl eq_refl)) Seg).
Qed.

Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns (add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop)bs buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Let I:=(fun x:state 64 F=>runtime_tables_owning x bs tx msg fence first X /\band_frame head x bs tab log buf).

Theorem band_driver endrun ret lower:
mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->lower<=clock endrun ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n(block_key_address bs)<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
outer_seed head bs tab ->message_tables_owning head bs tx msg fence first X ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->G x /\L x) ->
(forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
I x ->I y) ->
band_frame head endrun bs tab log buf /\rows_at_base endrun bs(band_end buf).
Proof.
intros Mh Run Time Fit Low Key Hi Bt After Addr Seed Tables Ready Step.
assert(Prefix:forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->I x).
{ intros x P;induction P as[|a b P IH On Iter];intros Again Lt.
- split;[exact(preserve_reservations_frame head (initial_frames head) bs tx msg fence first eq_refl X (seed_owned_runtime_tables head bs tx msg fence first X Tables))|intros u _;reflexivity].
- pose proof(evaluate_clock _ _ _ _ Iter)as T;change(clock b<=clock a-1)in T.
exact(Step a b P On Iter Again Lt(IH On ltac:(lia))). }
destruct(terminal_root_iteration head endrun ret (proj1 Mh) Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Gx & Live).
destruct(Prefix x Pr On ltac:(lia))as(Rt & Words).
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply beacon_live_frame;[exact Frame|exact Live]).
assert(Rm:runtime_tables_owning mid bs tx msg fence first X)by exact(preserve_reservations_frame x mid bs tx msg fence first Frame X Rt).
assert(Km:band_frame head mid bs tab log buf)by(change(band_frame head (state_frame mid)bs tab log buf);rewrite Frame;exact Words).
pose proof(band_outer _ _ _ _ _ _ Seed Km)as Em.
pose proof Em as(_ & _ & Td & Tk).
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit ltac:(lia) After ltac:(lia) Addr Epi)as((_ & Pres) & _ & _ & _ & Pass).
assert(Order:w2n tx<=w2n packet+96)by(destruct Rt as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Gap & _);lia).
pose proof(journal_band_frame mid ep bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) X tab buf
Lm (proj2(proj1(proj2 Gm))) Order Low Key Hi Bt Em Rm Pass)as K.
assert(Mem:memory endrun=memory ep)by exact(eq_trans(f_equal (@memory _ _)End)(root_restore_memory ep fin Root)).
split.
- intros u H;rewrite Mem,(K u H);exact(Km u H).
- exact(band_final_rows ep endrun bs tx msg fence first _ buf (Pres X Rm) Mem).
Qed.
End Driver.
End Qz2cda.

Module Qz2cdb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2b68 Qz3 Qz19ce Qz8b1 Qz141f Qze0 Qz26e9 Qz1da Qz5d5 Qz141e Qzd78 Qze1 Qz26ea Qz81 Qz321 Qz3b4 Qze3 Qz5 Qz1e Qz142d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import panLang.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Lemma band_head_words input ctxt s0 k lower sys after tailfin launch launched child head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start body sys ->reached body sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->reached process_launch_tail launch driver head ->
lower<=clock launch ->
exists post,evaluate(preparation,after)=(None,post) /\reached process_child_tail after prepared post /\
lower<=clock post /\(forall a,w2n a<scratchStart ->memory head a=memory post a).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Cs.
pose proof(path_code _ _ Cs _ _ At)as Ca.
destruct(driver_requires_prepared after head Ca(reached_trans _ _ _ _ _ _ Visit Head))as(x & Site).
destruct(reached_prepared_normal after x Ca Site)as(post & E).
assert(R:reached process_child_tail after prepared post).
{ change(reached(Seq panLang.Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact E].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
change(evaluate(Seq panLang.Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq preparation prepared,after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,E in Run.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared post) Run)
as(u & z & Path & V & _ & Actual).
assert(u=launch)by exact(unique_system_launch sys u launch Cs (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ R V))(reached_trans _ _ _ _ _ _ At Visit)).
subst u.
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p y f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p y f args prog0 ls sh C0 S0 A0 E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Root At)as G.
assert(T:lower<=clock post)by(pose proof(reached_clock _ _ _ _ V);lia).
destruct(snapshot_older_words input ctxt s0 k lower post launch D Un Pn(reached_trans _ _ _ _ _ _ G R) T Path)as(_ & Words).
destruct(launch_driver_older_words input ctxt s0 k lower launch launched child D Un Pn(reached_trans _ _ _ _ _ _ G Visit) Time Active Call)
as(en & mid & rv & h & last & out & Entry & In & Init & H & From & Drive & End & Saved).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as L.
assert(h=head)by exact(unique_system_driver sys h head Cs(reached_trans _ _ _ _ _ _ L H)(reached_trans _ _ _ _ _ _ L Head)).
subst h;exists post;split;[exact E|split;[exact R|split;[exact T|]]].
intros a A;exact(eq_trans(Saved Quiet a A)(Words a A)).
Qed.
End Qz2cdb.

Module Qz2cdc.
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
Import Qz17f6 Qz2c4e Qz2c4d Qz6aa Qzd4 Qz4a Qzed2 Qzf0d Qz5 Qzc08 Qz6a5 Qz1778 Qz1779 Qz10e4 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition band_handoff {F}(s:state 64 F)bs buf:=
forall t:state 64 F,(forall x,w2n x<scratchStart ->memory t x=memory s x) ->rows_at_base t bs(band_end buf).

Lemma runtime_band_handoff {F}(s:state 64 F)bs tx msg fence first owns buf:
runtime_tables_owning s bs tx msg fence first(band_owns owns bs buf) ->band_handoff s bs buf.
Proof.
intros(h & os & fs & ws & _ & _ & Lim & Bf & Tf & Fm & Mf & Top & _ & _ & O & _ & _ & G & _)
t Mem hp items B Ready q I b n Seg.
change(w2n heap_limit)with scratchStart in Lim.
assert(Same:forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)).
{ intros spec J;pose proof(block_record_offsets spec J).
unfold gas_cell;apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(aligned_rows s t bs _ _ _ Same B O q I)as(r & Ir & E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R & Apart).
assert(Hi:w2n(table_address r)+88<=w2n heap_limit).
{ destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((HR & NR & OR) & _) & _);lia. }
assert(q=r).
{ rewrite <-(read_reusable_instance t hp q(fresh_instance_is_reusable t hp q(Ready q I))),<-E.
rewrite(read_instance_older_words s t 0 heap_limit(table_address r)ltac:(lia) Hi).
- exact(read_reusable_instance s h r R).
- intros x _ L;change(w2n heap_limit)with scratchStart in L;apply Mem;lia. }
subst q;exact(Apart _ _ b n (or_intror(conj eq_refl eq_refl)) Seg).
Qed.
End Qz2cdc.

Module Qz2cdd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2c50 Qz2cdb Qz2cdc Qz2ab3 Qz2c4d Qz3 Qz4a Qz8b1 Qz1da Qz5d5 Qzd78 Qz81 Qz54 Qz321 Qz3b4 Qz5 Qz1e Qz8f2 Qz1778.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import panLang.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem band_driver_split input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start body sys ->reached body sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->reached process_launch_tail launch driver head ->
lower<=clock launch ->state_frame tailfin=state_frame endrun ->
w2n(block_key_address bs)<=w2n buf ->w2n buf<=scratchStart ->outer_seed after bs tab ->
(forall post,evaluate(preparation,after)=(None,post) ->
lower<=clock post ->band_frame after post bs tab log buf /\band_handoff post bs buf) ->
(outer_seed head bs tab ->rows_at_base head bs(band_end buf) ->
band_frame head endrun bs tab log buf /\rows_at_base endrun bs(band_end buf)) ->
band_frame after tailfin bs tab log buf /\rows_at_base tailfin bs(band_end buf).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time Back Key Hi Seed Prep Drive.
destruct(band_head_words input ctxt s0 k lower sys after tailfin launch launched child head
D U P Root At Run Visit Call Active Quiet Head Time)as(post & E & R & T & Keep).
destruct(Prep post E T)as(K & S).
assert(H:band_frame after head bs tab log buf).
{ apply(band_frame_trans after post head bs tab log buf K).
destruct Seed as(_ & _ & Bt & Tk).
intros x W;apply Keep;destruct W as[A|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);lia. }
pose proof(S head Keep)as Snap.
destruct(Drive (band_outer _ _ _ _ _ _ Seed H) Snap)as(End & Rows).
change(band_frame after (state_frame tailfin)bs tab log buf /\rows_at_base(state_frame tailfin)bs(band_end buf)).
rewrite Back;exact(conj(band_frame_trans after head endrun bs tab log buf H End)Rows).
Qed.
End Qz2cdd.

Module Qz2cde.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzcdc Qz8c3 Qz8d6 Qzd64 Qz8d7 Qz3 Qz17c Qz1 Qz450 Qz23 Qz184 Qza9e Qz18 Qzddf Qz8d8 Qz5d5 Qzd5d Qz81 Qz8b8 Qzcda Qz54 Qz3ab Qz66f Qza9f Qz679 Qzde0 Qz5 Qz1e Qz8f2 Qz6a5 Qz8dd Qzce0 Qz159 Qz5ad Qz8c5 Qzce1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent guest_table.
Import lemmas.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem band_lookup_origin input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists st last rv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\
has_word sys(strlit "target")target /\heap_ptr_at sys tx /\(112<=w2n tx ->block_prefix_frame sys st tx) /\
(exists ct lim,code_row_at st tx ct lim /\w2n tx+72<=w2n ct /\allocated_through(w2n lim)(globals st)) /\
exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]. }
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qza9f.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(Gs:active_block_transaction_tables second bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_address second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia) SecondAddr Second)as(Post & Keep).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.

assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:heap_ptr_at second hp).
{ change(heap_ptr_at(state_frame second)hp);now rewrite Entry. }
pose proof(two_marks_older_block_words start sys mid mark after second st target lower owner hp M
(declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap
U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
pose proof SecondOwner as Ts2;pose proof SecondHeap as Hp2.
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto) ltac:(change(48<=72);lia))as(ct & limit & Row & Gap & Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (mark_read_call 8 "addr",second) (proj1 Ms) eq_refl _ _ Second);exact Ts2. }
assert(Rs:stored_record_table st owner ct limit code_row).
{ apply(live_mark_keeps_later_row second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first [change(48<=72);lia|unfold table_key_width;lia|change(leaf_table_slot(state_frame second)owner 8 src);rewrite Entry;exact Src|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Entry;exact Live|change(stored_record_table(state_frame second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:allocated_through(w2n limit)(globals st)).
{ apply(mark_heap_credit (w2n limit) _ (proj1 mark_heap_checks) second st _ Ms ltac:(exists hp;split;[exact Hp2|lia]) Second Logic.I). }
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
pose proof Gs as(h0 & os & fs & _ & _ & _ & _ & _ & _ & T0 & _).
rewrite SecondOwner in T0;injection T0 as <-.
split;[exact Target|split;[exact(proj1 Old)|split;[exact(proj2 Old)|split]]].
- exists ct,limit;split;[exact(conj TsS Rs)|split;[lia|exact Credit]].
- exists result;exact(conj Final Cont).
Qed.
End Qz2cde.

Module Qz2cdf.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import Qz662 Qz2ab3 Qz2c4d Qz6aa Qzd4 Qz3 Qz1 Qz4a Qz18 Qzc0c Qzed2 Qz1620 Qz5 Qz670 Qzc08 Qzd5f Qz8f2 Qz6a5 Qz1778 Qz1779 Qz159 Qzd60 Qz10e4 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Only the block rows participate in this separation argument. No
   placement assumption about the transaction rows is needed. *)
Theorem read_set_band {F}(s t:state 64 F)hp (owns:word 64->N->Prop) bs tab log buf pre r key value ret:
List.Forall2(represents_block_row s bs)block_rows pre ->
represents_block_row s bs account_index_table r ->
instance_group s hp owns(pre++[r]) ->List.NoDup(map table_address(pre++[r])) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns bs 80 ->outer_seed s bs tab ->rows_at_base s bs(band_end buf) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n hp ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,owns b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
band_frame s t bs tab log buf /\rows_at_base t bs(band_end buf).
Proof.
intros Pre R Gr ND Bounds Bs Seed R0 Key Log End Query Fit Ptr Al Hi M T K V Run.
pose proof Seed as(Slot & _ & Bt & Tk).
destruct(Bounds _ _ Bs)as(L & _ & H).
pose proof(w2n_lt hp)as Cap.
pose proof(band_end_exact buf ltac:(lia))as Eq.
assert(Bind:List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])(pre++[r])).
{ apply List.Forall2_app;[exact Pre|constructor;[exact R|constructor]]. }
pose proof(R0 hp _ Bind(fun q I=>proj1(proj1 Gr q I)))as Gap.
set(X:=with_receipt_region owns (block_key_address bs)(band_end buf)).
assert(Bx:forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|[-> ->]];[exact(Bounds b n O)|unfold receipt_region_size;lia]. }
destruct(set_group_member s t hp X pre r [] key value ret
(extend_receipt_group s hp _ _ _ _ Gr Gap) ND Bx
ltac:(intros a Q;destruct(Query a Q)as(b & n & O & C);exists b,n;split;[left;left;exact O|exact C])
Fit Ptr Al Hi M T K V Run)as(top & arrays & _ & _ & _ & Gt & Keep).
split.
- intros a [Inside|[Handle|Root]].
+ apply(Keep (block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)));
[left;right;auto|unfold contained_word,receipt_region_size;lia].
+ subst a;apply(Keep bs 80);[left;left;exact Bs|unfold contained_word;rewrite frame_slot_offset by lia;lia].
+ destruct(row_binding_member s bs block_rows pre (Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & P & ((_ & Q) & _)).
change(gas_cell s bs 32=Word(table_address q))in Q.
rewrite Slot in Q;injection Q as A.
subst a;apply(Keep tab 88).
* right;exists q;split;[rewrite P,List.app_nil_r;apply in_elt|left;auto].
* unfold contained_word;rewrite frame_slot_offset by lia;lia.
- assert(Same:forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)).
{ intros spec In;pose proof(block_record_offsets spec In)as O.
unfold gas_cell;apply(Keep bs 80);[left;left;exact Bs|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros h xs BindT Ready q I c k Seg.
destruct(aligned_rows s t bs _ xs _ Same BindT Bind q I)as(i & Ii & Ai).
assert(Member:exists m,List.In m(pre++[replace_arrays r arrays]) /\table_address m=table_address q).
{ apply in_app_or in Ii as[Ip|[<-|[]]].
- exists i;split;[apply in_or_app;left;exact Ip|exact Ai].
- exists(replace_arrays r arrays);split;[apply in_or_app;right;left;reflexivity|exact Ai]. }
destruct Member as(m & Im & Am).
destruct(proj1 Gt m Im)as(Rm & Apart).
assert(E:q=m)by exact(reusable_address_unique t h top q m(fresh_instance_is_reusable t h q(Ready q I))
(fresh_instance_is_reusable t top m Rm)(eq_sym Am)).
subst q;exact(Apart _ _ c k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End Qz2cdf.

Module Qz2ce0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd64 Qz2cdf Qz2ab3 Qz2c4d Qz6aa Qz3 Qz1 Qz8d5 Qzd5e Qz18 Qzde4 Qzc0c Qzd5d Qz54 Qz5 Qzc08 Qz8f2 Qz1778 Qz159 Qzd60.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Lemma band_mark_read {F}(s t:state 64 F) bs pl rows n bo arr tx ownerLog builder addr ret tab log buf:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx ownerLog builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
outer_seed s bs tab ->rows_at_base s bs(band_end buf) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
active_block_transaction_tables t bs pl rows n bo arr tx ownerLog builder /\
band_frame s t bs tab log buf /\rows_at_base t bs(band_end buf).
Proof.
intros M G Low High Addr Run Seed R0 Key Log End.
split;[exact(proj1(mark_active_block_read s t bs pl rows n bo arr tx ownerLog builder addr ret M G Low High Addr Run))|].
destruct G as(hp & old & fresh & H & Al & Max & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre & tail & Pre & Last & ->).
inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
destruct(returning_block_mark s t bs (table_address r) ret (proj1 M) Bs (proj1 Br) Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
set(X:=plus_tx_record(withdrawal_block_regions bs pl rows n ownerLog bo arr builder tx)tx).
assert(Sub:instance_group s hp X (pre++[r])).
{ split.
- intros q I;exact(proj1 Gr q(in_or_app _ _ _(or_introl I))).
- intros q p I J;exact(proj2 Gr q p(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
assert(Bx:X bs 80)by(left;left;auto).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(proj1(proj2 Br))as W;change(table_bytes r=20)in W.
assert(Call:forall x:state 64 F,state_frame x=state_frame s ->
has_word x(strlit "t")(table_address r) ->has_word x(strlit "key")addr ->has_word x(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,x)=(Some(panSem.Return rv),fin) ->
band_frame x fin bs tab log buf /\rows_at_base fin bs(band_end buf)).
{ intros x E A B C D.
refine(read_set_band x fin hp X bs tab log buf pre r addr (n2w 1) rv _ _ _ Unique Bounds Bx _ _ Key Log ltac:(lia)
_ ltac:(rewrite W;lia) _ Al Max _ A B C D).
- change(List.Forall2(represents_block_row(state_frame x)bs)block_rows pre);rewrite E;exact Pre.
- change(represents_block_row(state_frame x)bs account_index_table r);rewrite E;exact Br.
- change(instance_group(state_frame x)hp X (pre++[r]));rewrite E;exact Sub.
- change(outer_seed(state_frame x)bs tab);rewrite E;exact Seed.
- change(rows_at_base(state_frame x)bs(band_end buf));rewrite E;exact R0.
- rewrite W;exact(preblock_query_covered bs pl rows n ownerLog bo arr builder tx addr 20 Low High Fit).
- change(heap_ptr_at(state_frame x)hp);rewrite E;exact H.
- change(mapped(state_frame x));rewrite E;exact M. }
destruct(Call en Entry T K V Body)as(Fr & R).
split.
- intros a P;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Fr a P).
- change(rows_at_base(state_frame t)bs(band_end buf));rewrite Exit;exact R.
Qed.
End Qz2ce0.

Module Qz2ce1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd64 Qz2746 Qz2ab3 Qz2c4d Qz8d7 Qz6aa Qz6a8 Qz44f Qz4a Qzd5e Qz23 Qz18 Qz8e9 Qz5d5 Qzd5d Qze1 Qz81 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz1778 Qzc06 Qzd5b Qzd60 Qzcee Qzd14.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
(* The witness decode after a block read keeps the lowered-base receipt rows: every old row segment lies above lo and below hp. *)
Theorem band_witness input ctxt s0 k en last lower bs pl rows n bo arr tx ownerLog builder buf tab log nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx ownerLog builder ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
outer_seed en bs tab ->rows_at_base en bs(band_end buf) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_frame en last bs tab log buf /\rows_at_base last bs(band_end buf).
Proof.
intros D start At Nib lo L U P Inv Run Time Seed R0 Key Log Btx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct Inv as(hp & os & fs & Hp & Al & Hi & BsFit & TxFit & Bg & Tg & Br & Tr & ND & Gr & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(w2n_lt hp)as Cap.
split.
- destruct Seed as(_ & _ & Bt & Tk).
intros x P0;apply Old;destruct P0 as[A|[-> | -> ]];try rewrite frame_slot_offset by lia;lia.
- set(X:=plus_tx_record(withdrawal_block_regions bs pl rows n ownerLog bo arr builder tx)tx).
assert(Prefix:X(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Gt:instance_group last hp X (os++fs)).
{ apply(group_data_frame en last hp hp X _ Gr (N.le_refl _) Dom Byte).
intros r b len x I S Cell.
destruct(proj1 Gr r I)as((V & Wd & Wide & Live) & Apart).
destruct(table_contents_segments en hp _ _ _ _ Live V Wide _ _ S)as(Lb & Min & End).
pose proof(Apart _ _ _ _ Prefix S)as Clear;unfold segment_apart in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
unfold contained_word in Cell;apply Old;lia. }
refine(rows_transfer_same_old en last hp hp bs _ os Br _ (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))
(fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_introl I)))) R0).
apply(transfer_table_bindings en last bs _ _ 80 ltac:(lia));[|split;[exact Dom|]|exact Br].
+ intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Ir)|reflexivity].
+ intros x Cx;apply Old;unfold contained_word in Cx;lia.
Qed.
End Qz2ce1.

Module Qz2ce2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd64 Qz13a9 Qz2c50 Qz2ce0 Qz2ce1 Qz2ab3 Qz2c4d Qz8d7 Qz3 Qz17c Qz1 Qz450 Qz44f Qz23 Qz18 Qz8e9 Qz2ac Qz5d5 Qz5bd Qzcdb Qze1 Qz81 Qz8b8 Qz54 Qzf7 Qze3 Qz5 Qz1e Qz8f2 Qz1778 Qzab6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem band_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx ownerLog builder target rv tab log buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx ownerLog builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
has_word sys(strlit "target")target ->
outer_seed st bs tab ->rows_at_base st bs(band_end buf) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_frame st last bs tab log buf /\rows_at_base last bs(band_end buf).
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target Seed R0 B Log Bt.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(band_frame st (state_frame last)bs tab log buf /\rows_at_base(state_frame last)bs(band_end buf)).
rewrite Eq;exact(conj(fun a _=>eq_refl)R0).
- assert(MarkG:active_block_transaction_tables en bs pl rows n bo arr tx ownerLog builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx ownerLog builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
assert(S0:outer_seed en bs tab)by(change(outer_seed(state_frame en)bs tab);rewrite Entry;exact Seed).
assert(B0:rows_at_base en bs(band_end buf))by(change(rows_at_base(state_frame en)bs(band_end buf));rewrite Entry;exact R0).
destruct(band_mark_read en fin bs pl rows n bo arr tx ownerLog builder target v tab log buf Me MarkG Low High Key Mark S0 B0 B Log Bt)as(Fin & Kept & R1).
assert(Gw:active_block_transaction_tables before bs pl rows n bo arr tx ownerLog builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx ownerLog builder);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(actual_allocated_system_lookup_word start sys target M (declaration_base _ _ _ D) Sys Target)as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) (function_body guestFn_process_unchecked_system_transaction) sys after_block_read before Cs ltac:(vm_compute;reflexivity) AtW)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post));exact Nib. }
pose proof(band_outer _ _ _ _ _ _ S0 Kept)as S1.
assert(S2:outer_seed before bs tab)by(change(outer_seed(state_frame before)bs tab);rewrite Next;exact S1).
assert(R2:rows_at_base before bs(band_end buf))by(change(rows_at_base(state_frame before)bs(band_end buf));rewrite Next;exact R1).
destruct(band_witness input ctxt s0 k before done_ lower bs pl rows n bo arr tx ownerLog builder buf tab log nib rv
D (reached_trans _ _ _ _ _ _ Sys AtW) N ltac:(lia) U P Gw Read ltac:(lia) S2 R2 B Log Bt)as(W & R3).
split.
+ intros a P0;change(memory(state_frame last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite(W a P0).
change(memory(state_frame before)a=memory(state_frame st)a);rewrite Next,<-Entry;exact(Kept a P0).
+ change(rows_at_base(state_frame last)bs(band_end buf));rewrite Exit;exact R3.
Qed.
End Qz2ce2.

Module Qz2ce3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8cb Qzc0b Qz6aa Qz6a5 Qz176a Qz2ab2 Qz158 Qz1778 Qzd4 Qz8f2.
Import Qz4a Qzd52 Qz11df Qz2ab3 Qz670 Qz1620.
Import Qz2c4d Qz181c Qz1394.
Import Qz2a83 Qz8d7 Qz8dd Qzde0 Qzce0 Qz13ac Qz159 Qz16a0 Qz10e3 Qzd57 Qz1051 Qz31b Qz5d5 Qz2ac Qze3 Qz1e Qz18 Qz81 Qz5 Qz3 Qz1 Qz3ab Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma older_band {F}(s t:state 64 F)bs tab log buf hp:
sourceBase<=w2n bs ->outer_seed s bs tab ->88<=w2n log ->
w2n(block_key_address bs)<=w2n buf ->w2n buf<=w2n hp ->
block_prefix_frame s t hp ->band_frame s t bs tab log buf.
Proof.
intros Low (_ & _ & Bt & Tk) L K B (_ & _ & _ & Keep) a P.
change sourceBase with 2701131776 in Low.
pose proof(w2n_lt hp).
apply Keep;destruct P as[A|[-> | -> ]];try rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2ce3.

Module Qz2ce4.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import Qz17f6 Qz2c4d Qz6aa Qzd4 Qz4a Qzc0b Qzc0c Qzed2 Qz5 Qz670 Qzc08 Qz8f2 Qz6a5 Qz1778 Qz8cb Qz1779 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Arrays can grow during lookup. Their descriptors remain in the
   original block headers and are completely determined by those words. *)
Definition band_headers {F}(s:state 64 F)bs:=
forall spec,List.In spec(block_rows++[account_index_table]) ->
exists h,gas_cell s bs(record_offset spec)=Word h /\w2n bs+80<=w2n h /\w2n h+88<=w2n(block_key_address bs).

Lemma initial_band_headers {F}(s:state 64 F)bs:
initial_block_tables s bs ->band_headers s bs.
Proof.
intros(L & _ & Ordered) spec I.
destruct(ordered_row_member s bs _ _ _ spec I Ordered)as(h & stop & A & ((_ & Slot) & Size & _) & B).
exists h;split;[exact Slot|lia].
Qed.

Lemma band_headers_keep {F}(s t:state 64 F)bs:
w2n bs+80<=w2n(block_key_address bs) ->band_headers s bs ->
(forall x,contained_word bs 80 x ->memory t x=memory s x) ->band_headers t bs.
Proof.
intros B H W spec I;destruct(H spec I)as(h & Slot & Range).
exists h;split;[|exact Range].
unfold gas_cell in *;rewrite W;[exact Slot|].
pose proof(block_record_offsets spec I);unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt(block_key_address bs));lia);lia.
Qed.

Lemma band_headers_member {F}(s:state 64 F)bs specs items:
band_headers s bs ->List.Forall2(represents_block_row s bs)specs items ->
(forall q,List.In q specs ->List.In q(block_rows++[account_index_table])) ->
forall m,List.In m items ->w2n bs+80<=w2n(table_address m) /\w2n(table_address m)+88<=w2n(block_key_address bs).
Proof.
intros H P;induction P as[|q r qs rs B P IH];intros Sub m Im;[contradiction|].
destruct Im as[<-|J].
- destruct(H q(Sub _ (or_introl eq_refl)))as(h & Slot & Size).
rewrite(proj2(proj1 B))in Slot;injection Slot as <-;exact Size.
- apply IH;[intros i I;apply Sub;right;exact I|exact J].
Qed.

Theorem band_rows_by_headers {F}(s t:state 64 F)bs buf hp items:
w2n bs+80<=w2n(block_key_address bs) ->band_headers s bs ->rows_at_base s bs(band_end buf) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall q,List.In q items ->instance_ready s hp q) ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n(block_key_address bs) ->memory t x=memory s x) ->
band_headers t bs /\rows_at_base t bs(band_end buf).
Proof.
intros B H R Br Ready W;split.
- apply(band_headers_keep s t bs B H);intros x C;unfold contained_word in C;apply W;lia.
- intros h xs Bt Rt q I c k Seg.
assert(Same:forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)).
{ intros spec J;pose proof(block_record_offsets spec J).
unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt(block_key_address bs));lia);lia. }
destruct(aligned_rows s t bs _ xs items Same Bt Br q I)as(m & Im & Addr).
destruct(band_headers_member s bs _ _ H Br (fun _ i=>i) m Im)as(A & C).
assert(E:q=m).
{ rewrite <-(read_reusable_instance t h q(fresh_instance_is_reusable t h q(Rt q I))),<-Addr.
rewrite(read_instance_older_words s t (w2n bs)(block_key_address bs)(table_address m)ltac:(lia) C W).
exact(read_reusable_instance s hp m(fresh_instance_is_reusable s hp m(Ready m Im))). }
subst q;exact(R hp items Br Ready m Im c k Seg).
Qed.
End Qz2ce4.

Module Qz2ce5.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Theorem active_block_lookup_owned input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv b len a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->
w2n bs<=w2n a ->memory last a=memory st a.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Owned Cell Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(memory(state_frame last)a=memory st a);now rewrite Eq.
- assert(MarkG:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof Gw as(hp & old & fresh & Hp & _ & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read before D Sys AtW)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
destruct(Bounds _ _ Owned)as(_ & _ & Top).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ a=memory before a).
{ apply(witness_word_kept before done_ a rv (path_code _ _ (proj1 M) _ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib a lower rv D Root Hp Hi ltac:(unfold contained_word in Cell;lia) Nib ltac:(lia) ltac:(lia) U P Read ltac:(lia)). }
change(memory(state_frame last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(state_frame before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept b len a Owned Cell);change(memory(state_frame en)a=memory st a);now rewrite Entry.
Qed.
End Qz2ce5.

Module Qz2ce6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd64 Qz8d7 Qz3 Qz1 Qz450 Qz23 Qz18 Qzddf Qz5d5 Qzd5d Qz81 Qz8b8 Qzcda Qz54 Qza9f Qz679 Qzde0 Qz5 Qz1e Qz8f2 Qz6a5 Qzce0 Qz159 Qz8c5 Qzce1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent guest_table.
Import lemmas.
Import alignment.
Import Qz2cde Qz2ce2 Qz2ce3 Qz2ab3 Qz2c4d Qz2c50 Qz1778 Qz176a Qzc0b Qz44f.
Local Opaque guest_table.
Import Qz8dd Qz3ab Qz2a89 Qzc54 Qzde5 Qz8cb Qze1 Qz6a4 Qz184 Qz676 Qz6aa.
Import Qz2ce4 Qz2ce5 Qz670.
Definition band_code_tables {F}(s:state 64 F)bs (buf:word 64):=
band_headers s bs /\exists tx ct lim,w2n buf<=w2n tx /\w2n tx+72<=w2n ct /\code_row_at s tx ct lim /\
allocated_through(w2n lim)(globals s) /\
exists pl rows n bo arr j builder,active_block_transaction_tables s bs pl rows n bo arr tx j builder.
Theorem band_result log buf tab out input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
initial_block_tables sys bs ->outer_seed sys bs tab ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) ->
FLOOKUP(globals sys)(strlit "bo")=Some(ValWord out) ->w2n out+88<=w2n buf ->w2n(block_key_address bs)<=w2n out ->
exists result target,has_word sys(strlit "target")target /\band_frame sys result bs tab log buf /\
rows_at_base result bs(band_end buf) /\band_code_tables result bs buf /\system_code_continuation sys result fin target ret.
Proof.
intros D start Sys U P Time Run Low Bs Prep Init Seed Sp Key L Buf Name OldOut OutKey.
destruct(band_lookup_origin input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys U P Time Run Low Bs Prep)
as(st & last & rv & target & tx & j & builder & Site & Read & Cut & Addr & Order & Lo & Hi & Group &
Target & Tx & Prefix & (ct & lim & Code & Gap & Credit) & result & Exit & Next).
destruct Prep as(h & jl & base & b & items & H & _ & B & _ & _ & Bound & _).
rewrite Buf in B;injection B as <-.
unfold heap_ptr_at in H,Tx;rewrite Tx in H;injection H as <-.
pose proof Seed as(_ & _ & Bt & Tk).
specialize(Prefix ltac:(lia)).
pose proof(older_band sys st bs tab log buf tx Low Seed ltac:(lia) ltac:(lia) ltac:(lia) Prefix)as W.
destruct Prefix as(_ & Dom & _ & Old).
assert(I:initial_block_tables st bs).
{ apply(initial_block_tables_frame sys st bs Init Dom).
intros x A C;apply Old;lia. }
destruct(band_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv tab log buf
D Sys Site U P Group Sp Addr Lo ltac:(lia) Read ltac:(rewrite Run;exact Time) Target
(band_outer _ _ _ _ _ _ Seed W) (initial_block_receipt_rows st bs _ _ Low I (N.le_refl _)) Key L ltac:(lia))as(Keep & Rows).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv
D Sys Site U P Group Sp Addr Lo ltac:(lia) Read ltac:(rewrite Run;exact Time))as G.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(returning_marked_heap_floor block_lookup_tail st last (w2n lim) rv (path_code _ _ (path_code _ _ (proj1 M) _ _ Sys) _ _ Site) eq_refl eq_refl eq_refl Credit Read)as Limit.
destruct(matched_block_lookup_code_row input ctxt s0 k sys st last lower out 24 target tx ct lim rv D Sys Site U P
ltac:(rewrite Run;exact Time) Name ltac:(lia) ltac:(lia) Gap Credit Code Addr Read)as(Rlast & _).
{ intros en Visit Frame Input;left.
destruct I as(_ & _ & Ordered).
destruct(ordered_row_member st bs _ _ (block_rows++[account_index_table]) account_index_table ltac:(apply in_or_app;right;left;reflexivity) Ordered)
as(br & frontier & _ & (Slot & _ & Empty) & Top).
destruct Group as(h & os & fs & _ & _ & _ & _ & _ & Bst & _).
exists bs,br,frontier.
split;[change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bst|].
change(leaf_table_slot(state_frame en)bs 72 br /\empty_owned_table(state_frame en)frontier br 20 24 no_segments /\w2n frontier<=w2n out).
rewrite Frame;exact(conj Slot(conj Empty (N.le_trans _ _ _ Top OutKey))). }
exists result,target;split;[exact Target|split;[|split;[|split;[|exact Next]]]].
- change(band_frame sys(state_frame result)bs tab log buf);rewrite Exit;exact(band_frame_trans _ _ _ _ _ _ _ W Keep).
- change(rows_at_base(state_frame result)bs(band_end buf));rewrite Exit;exact Rows.
- change(band_code_tables(state_frame result)bs buf);rewrite Exit.
split.
{ apply(band_headers_keep st (state_frame last) bs ltac:(lia) (initial_band_headers st bs I)).
intros x Cx;exact(active_block_lookup_owned input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv bs 80 x
D Sys Site U P Group Sp Addr Lo ltac:(lia) Read ltac:(rewrite Run;exact Time)
(or_introl(or_introl(conj eq_refl eq_refl))) Cx (proj1 Cx)). }
exists tx,ct,lim;split;[lia|split;[exact Gap|split;[exact Rlast|split;[exact Limit|]]]].
exists pl,rows,n,bo,arr,j,builder;exact G.
Qed.
End Qz2ce6.

Module Qz2ce7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd64 Qz8d7 Qz3 Qz1 Qz450 Qz23 Qz18 Qzddf Qz5d5 Qzd5d Qz81 Qz8b8 Qzcda Qz54 Qza9f Qz679 Qzde0 Qz5 Qz1e Qz8f2 Qz6a5 Qzce0 Qz159 Qz8c5 Qzce1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent guest_table.
Import lemmas.
Import alignment.
Import Qz2cde Qz2ce2 Qz2ce3 Qz2ab3 Qz2c4d Qz2c50 Qz1778 Qz176a Qzc0b Qz44f.
Local Opaque guest_table.
Import Qz2ac Qz2ce6 Qz2085 Qz1400 Qz1f4c Qzcc1 Qz2ab4 Qz180a Qzcb8 Qz16a0 Qz13ac Qz1051 Qzd52.
Theorem first_beacon_band_result input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->system_call_entry beacon_args b sys ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->
initial_block_tables sys bs ->outer_seed sys bs tab ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
system_builder_geometry sys bs tx arr buf floor ->
exists result target,has_word sys(strlit "target")target /\band_frame sys result bs tab log buf /\
rows_at_base result bs(band_end buf) /\band_code_tables result bs buf /\system_code_continuation sys result fin target ret.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(initialized_first_slab_layout input ctxt s0 k sys lower D Sys Cut U P)
as(b2 & first & owner & p & rs & n0 & o & a & lo & buf2 & hp & At2 & First & Same & Which & Low & Bs & Prepared & Front & _).
pose proof(unique_beacon_call_state start b2 b(proj1 M)At2 At)as ->.
destruct Which as[Eq|Later];[subst first|exfalso;exact(canonical_not_after b first sys (path_mapped _ _ _ _ M At) Entry First Later)].
destruct Pair as((B & _) & (idx & h & key & j & hdr & t0 & _ & _ & J0 & _ & _ & _ & LogEnd & BA & (Name & _) & _) & _).
rewrite B in Bs;injection Bs as <-.
rewrite J in J0;injection J0 as <-.
destruct Geo as[Buf _ _ Bound _ _ _].
pose proof(packet_system_key input ctxt s0 k sys lower bs log D Sys Cut U P B J)as Key.
exact(band_result log buf tab bo input ctxt s0 k sys fin lower bs p rs n0 o a ret D Sys U P Time Run Low B Prepared Init Seed Front
Key ltac:(lia) Buf Name ltac:(lia) ltac:(lia)).
Qed.
End Qz2ce7.

Module Qz2ce8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Import Qzceb.
Theorem code_lookup_separated_word {F}(s t:state 64 F)owner tab stop buf ret a:
mapped s ->code_row_at s owner tab stop ->
w2n owner+72<=w2n tab ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
(w2n a+8<=w2n buf \/w2n buf+52<=w2n a) ->
(w2n a+8<=w2n tab \/w2n tab+(w2n stop-w2n tab)<=w2n a) ->memory t a=memory s a.
Proof.
intros M R Gap Buf Floor Run Outside KeyTab.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(_ & Keep)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
pose proof(empty_mark_byte_frame u mid code_row "k" owner tab stop key Mu Ts Row Key Write)as Fr.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
rewrite(f_equal(fun pair=>fst pair a) All : memory t a=memory mid a).
rewrite(Fr a KeyTab).
change(memory z a=memory s a);rewrite(Keep a Outside);exact(f_equal(fun pair=>fst pair a) Before).
Qed.
End Qz2ce8.

Module Qz2ce9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11e9 Qz11df Qz11e0 Qz11e7 Qzc54 Qzdfc Qz3b7 Qz382.
Import lemmas.
Import SourceSemantics.
Import asm.
Import Parameters.
Import alignment.
Import Base.
Import Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3.
Import Qz6fe Qz3ae Qzd4 Qz3 Qz17c Qzfdb Qzcef Qzfdd Qzfde Qz1 Qzbce.
Import Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz318 Qz44f Qz4a Qz17b Qz32a.
Import Qz23 Qz319 Qz3ac Qz333 Qz3ad Qz31b Qz378 Qz31f Qz6ad Qzcfc Qz44a Qz45a.
Import Qzaac Qz3de Qz7 Qz414 Qz416 Qz41a Qz18 Qz64a Qz649 Qz629 Qz627.
Import Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qz9d Qz67 Qzd03 Qz5bf Qz5be Qzfe0.
Import Qz2ac Qz5d5 Qz5bd Qz61c Qze1 Qz630 Qz31e Qz5fa Qz81 Qz88f.
Import Qz5fc Qz54 Qz55 Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b Qz329 Qze3 Qze97.
Import Qz62d Qz5 Qz709 Qz1e Qzaa7 Qz331 Qz600 Qz5ff Qz647 Qz159 Qzff0.
Import Qzfef Qzff1 Qz173 Qz16f Qz8f Qz17a Qz5bb Qz4f Qz697 Qzcf1 Qzab6.
Import Qzfdc Qzfee Qzfe1 Qz4d Qz8c Qzdd Qzef Qzd0 Qza1 Qzed Qzf0 Qz2c.
Import Qzf1 Qz4c Qz42 Qzf2 Qz3a0 Qz2b5 Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec.
Import Qz3e4 Qze74 Qz88c Qze75 Qzde Qze76 Qze77 Qze78 Qze79 Qze7d Qze7e Qze7f.
Import Qze80 Qze82 Qz60f Qz6b4 Qz2c2 Qz458 Qz456 Qz2df Qz45c Qze83 Qze84 Qze87.
Import Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qzc14 ProtectedGlobal Qz304 Qzfa7 Qze89 Qzfd0 Qzff2.
Import Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qzdbc Qz6f5 Qz1000.
Import Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb.
Import Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qze8e Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d.
Import Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196.
Import Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194.
Import Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7.
Import Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qz1c6 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa.
Import Qz6a5 Qzc0c Qzddd Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz3ab Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz4f9 Qz3b8.
Import Qzf7 Qz2db Qz453 Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec.
Import Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe.
Import Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c.
Import Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc.
Import Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21.
Import Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b.
Import Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f.
Import Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f.
Import Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0.
Open Scope N_scope.
Import Qz11ed.
Theorem setup_slab_message_floor {F}(x y:state 64 F)lo floor rv:
88<=w2n lo ->setup_inv x lo floor x ->
evaluate(setup_from_te,x)=(Some(panSem.Return rv),y) ->
exists c q z msg,q=system_out_bind /\reached setup_from_te x q c /\setup_inv x lo floor c /\
evaluate(q,c)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z /\has_word c(strlit "m")msg /\w2n floor<=w2n msg.
Proof.
intros Lo88 I Run.
pose proof(reached_root setup_from_te x)as At.
assert(Fy:state_frame y=state_frame y)by reflexivity.
unfold setup_from_te in At,Run;cbn[function_body guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:setup_inv x lo floor ?c,Fy:state_frame y=state_frame ?zz,
Wm:has_word ?c(strlit "m")?mm |- _=>
exists c,q,zz,mm;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|split;[exact Fy|split;[exact Wm|lia]]]]]] end.
Qed.
End Qz2ce9.

Module Qz2cea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2ce4 Qz2ce6 Qz2ab3 Qz2c4d Qzd4 Qz3 Qz17c Qzaa1 Qz2ce8 Qz232d Qz4a Qz23 Qz6ad Qzcca Qz18 Qz2ac Qz81 Qz8cc Qz54 Qzde0 Qz5 Qz1e Qz8f2 Qz8dd Qz1778.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent guest_table.
Import lemmas.
Import alignment.
Local Opaque guest_table.
Import Qz1 Qz2ce9 Qz11ed Qz11e0 Qz11df Qz3b7 Qzdfc Qz3ab Qzd52.
Definition band_snapshot {F}(s:state 64 F)bs buf:=
forall t:state 64 F,(forall x,w2n bs<=w2n x ->w2n x+8<=w2n(block_key_address bs) ->memory t x=memory s x) ->
band_headers t bs /\rows_at_base t bs(band_end buf).

Lemma band_setup {F}(sys ready last:state 64 F) bs tab log buf rv:
mapped ready ->88<=w2n bs ->outer_seed sys bs tab ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
allocated_through(w2n buf)(globals ready) ->band_frame sys ready bs tab log buf ->
band_snapshot ready bs buf ->evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) ->
exists c z msg,reached system_ext_tail ready system_route c /\has_word c(strlit "m")msg /\
evaluate(system_route,c)=(Some(panSem.Return rv),z) /\state_frame last=state_frame z /\
w2n buf<=w2n msg /\allocated_through(w2n buf)(globals c) /\band_frame sys c bs tab log buf /\band_snapshot c bs buf.
Proof.
intros M Low Seed L B Floor Prefix Rows Tail.
assert(I:setup_inv ready bs buf ready)by(exact(conj M(conj eq_refl(conj(fun a _ _=>eq_refl)Floor)))).
destruct(setup_slab_message_floor ready last bs buf rv Low I Tail)as(c & q & z & msg & -> & At & (_ & _ & Cells & Heap) & Run & Exit & Name & MsgFloor).
rewrite(proj1 actual_system_out_bind)in At,Run.
exists c,z,msg;split;[exact At|split;[exact Name|split;[exact Run|split;[exact Exit|split;[exact MsgFloor|split;[exact Heap|split]]]]]].
- apply(band_frame_trans sys ready c bs tab log buf Prefix).
destruct Seed as(_ & _ & Bt & Tk).
intros x P;pose proof(w2n_lt buf);apply Cells;destruct P as[A|[-> | -> ]];try rewrite frame_slot_offset by lia;lia.
- intros t W;apply Rows;intros x A C;rewrite(W x A C);apply Cells;lia.
Qed.
End Qz2cea.

Module Qz2ceb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2ce4 Qz2ce6 Qz2ab3 Qz2c4d Qzd4 Qz3 Qz17c Qzaa1 Qz2ce8 Qz232d Qz4a Qz23 Qz6ad Qzcca Qz18 Qz2ac Qz81 Qz8cc Qz54 Qzde0 Qz5 Qz1e Qz8f2 Qz8dd Qz1778.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent guest_table.
Import lemmas.
Import alignment.
Local Opaque guest_table.
Import Qz2cea Qzc54 Qz3ab.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem band_code_continue input ctxt s0 k sys result fin bs tab log buf target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n buf ->
outer_seed sys bs tab ->band_frame sys result bs tab log buf ->
rows_at_base result bs(band_end buf) ->band_code_tables result bs buf ->
system_code_continuation sys result fin target ret ->
exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
band_frame sys ready bs tab log buf /\allocated_through(w2n buf)(globals ready) /\band_snapshot ready bs buf.
Proof.
intros D start Sys Bs L B Seed Prefix R0 (Headers & tx & ct & lim & Fit & Gap & Row &
(hp & H & Bound & Cap) & pl & rows & n & bo & arr & j & builder & Group)
(lookup & codefin & cv & At & Code & _ & (ready & last & Visit & Eq & Tail & Frame & Clock) & Carry).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys At)as(owner & G & Sk).
destruct location_keys_checked as(_ & _ & CBs & _).
rewrite(proj2(reached_keeps_key _ _ CBs _ _ _ _ (proj1 Ms)
(eq_refl:keeps_key(strlit "bs")after_init_name body=true) At)),Bs in G;injection G as <-.
destruct(Carry hp H Cap)as(next & New & Sizes & Ts & Dom & _ & Cells).
pose proof(proj1(proj2(proj2 Row)))as Size.
pose proof Seed as(_ & _ & Bt & Tk).
assert(Look:code_row_at lookup tx ct lim).
{ apply(code_row_frame_cells result lookup tx ct lim Row Ts Dom);unfold gas_cell.
- apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros i Sm;apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Keep:forall a,w2n a+8<=w2n buf ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory ready a=memory result a).
{ intros a A Apart.
change(memory(state_frame ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a).
rewrite(code_lookup_separated_word lookup codefin tx ct lim (block_key_address bs) cv a
(path_mapped _ _ _ _ Ms At) Look Gap Sk ltac:(lia) Code Apart ltac:(left;lia)).
apply Cells;lia. }
exists ready,last;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- apply(band_frame_trans sys result ready bs tab log buf Prefix).
intros x P;pose proof(w2n_lt hp);apply Keep;destruct P as[A|[-> | -> ]];try rewrite frame_slot_offset by lia;lia.
- split.
+ change(allocated_through(w2n buf)(globals(state_frame ready)));rewrite Eq.
refine(returning_marked_heap_floor (function_body guestFn_get_code) lookup codefin (w2n buf) cv
(proj1(path_mapped _ _ _ _ Ms At)) eq_refl eq_refl eq_refl _ Code).
exists next;split;[exact New|lia].
+ intros t Stable.
destruct Group as(h & os & fs & _ & _ & _ & _ & _ & _ & _ & Br & _ & _ & Gr & _).
apply(band_rows_by_headers result t bs buf h os ltac:(lia) Headers R0 Br).
* intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I)))).
* intros x A C;rewrite(Stable x A C);apply Keep;lia.
Qed.
End Qz2ceb.

Module Qz2cec.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1c3 Qzdfe Qz8b7 Qzd4 Qz3 Qz1 Qz5c0 Qz450 Qzd62 Qz176d Qz4a Qz23 Qz18 Qz3b5 Qz3b7 Qzdbd Qz2ac Qz5d5 Qz16a0 Qz2796 Qzef Qze1 Qz26ea Qz81 Qz8b8 Qzdbf Qzd75 Qzbfc Qz3b4 Qze3 Qz5 Qz1e Qzdfc Qzddd Qz13d3 Qz1691 Qz2791 Qz2793.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

(* Identify the actual system preparation reached after the wrapper's
   packet allocation and the opening of the root frame. *)
Theorem band_opening_words input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
forall c actual m,reached body sys system_route c ->has_word c(strlit "m")m ->
reached body sys process_child_tail actual ->
forall x,w2n x+8<=w2n m ->memory actual x=memory c x.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & AddrFit & LogFit & FZero & FJ & FCap & FSlot & FLeaf & FRoots) & JournalName & TxW & HdMsg &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
intros c actual m Csite Mc Here.
assert(Cs:code sys=guest_table)by exact(path_code _ _ (proj1 M) _ _ At).
assert(c=call)by exact(system_route_unique sys c call Cs Csite CallSite);subst c.
unfold has_word in Mc;rewrite Msg in Mc;injection Mc as <-.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_packet_reservation_txr wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame_pair call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots))))))) R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Span96 & Reservation & Pc & Finish & TxKeep).
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
pose proof(reached_trans _ _ _ _ _ _ E Process)as Psite.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Psite)as T;rewrite Run,Body in T;cbn[snd]in T;lia. }
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args b ls sh C0 S0 A E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_before_message_pair_rollback input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence)
(add_interval owns packet top) address D Un Pn (fun b len Own=>or_introl Own)
(reached_trans _ _ _ _ _ _ At Psite) Name Empty Reservation Recipients Pc Preserved Body BodyTime)
as(after & tailfin & _ & TailAt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Below).
assert(actual=after)by(eapply unique_system_preparation;[exact Cs|eapply reached_trans;[exact Here|apply child_tail_preparation_site]|exact(reached_trans _ _ _ _ _ _ Psite(reached_trans _ _ _ _ _ _ TailAt(child_tail_preparation_site after)))]).
subst actual;intros x End;rewrite(Below x End);exact(table_older_words _ _ _ _ Prefix x ltac:(lia)).
Qed.
End Qz2cec.

Module Qz2ced.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd64 Qz8d7 Qz3 Qz1 Qz450 Qz23 Qz18 Qzddf Qz5d5 Qzd5d Qz81 Qz8b8 Qzcda Qz54 Qza9f Qz679 Qzde0 Qz5 Qz1e Qz8f2 Qz6a5 Qzce0 Qz159 Qz8c5 Qzce1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent guest_table.
Import lemmas.
Import alignment.
Import Qz2cde Qz2ce2 Qz2ce3 Qz2ab3 Qz2c4d Qz2c50 Qz1778 Qz176a Qzc0b Qz44f.
Local Opaque guest_table.
Import Qz2ac Qz2ce6 Qz2085 Qz1400 Qz1f4c Qzcc1 Qz2ab4 Qz180a Qzcb8 Qz16a0 Qz13ac Qz1051 Qzd52.
Import Qz2ce7 Qz2ceb Qz2cea Qz3b7 Qz3ab Qze3 Qz8cc.
Theorem first_beacon_band_route input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->system_call_entry beacon_args b sys ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->
initial_block_tables sys bs ->outer_seed sys bs tab ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
system_builder_geometry sys bs tx arr buf floor ->
exists c z msg,reached (function_body guestFn_process_unchecked_system_transaction)sys system_route c /\
has_word c(strlit "m")msg /\evaluate(system_route,c)=(Some(panSem.Return ret),z) /\
w2n buf<=w2n msg /\allocated_through(w2n buf)(globals c) /\band_frame sys c bs tab log buf /\band_snapshot c bs buf.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo.
destruct(first_beacon_band_result input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret
D At Entry Sys U P Time Run Pair Init Seed J Geo)as(result & target & _ & Prefix & R0 & Tables & Cont).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct Pair as((B & _ & PL & Base & Width & _) & (idx & h & key & j & hdr & t0 & _ & _ & J0 & _ & _ & _ & LogEnd & BA & _) & _).
rewrite J in J0;injection J0 as <-.
destruct Geo as[_ _ _ Bound _ _ _].
pose proof(packet_system_key input ctxt s0 k sys lower bs log D Sys Cut U P B J)as Key.
assert(L:w2n log<=w2n buf)by lia.
destruct(band_code_continue input ctxt s0 k sys result fin bs tab log buf target ret D Sys B Key L Seed Prefix R0 Tables Cont)
as(ready & last & Visit & Tail & Frame & Clock & Through & H & Snap).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) Visit)as Mr.
change sourceBase with 2701131776 in Base.
destruct(band_setup sys ready last bs tab log buf ret Mr ltac:(lia) Seed Key L H Through Snap Tail)
as(c & z & msg & Path & Name & Route & _ & End).
exists c,z,msg;exact(conj(reached_trans _ _ _ _ _ _ Visit Path)(conj Name(conj Route End))).
Qed.
End Qz2ced.

Module Qz2cee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd64 Qz8d7 Qz3 Qz1 Qz450 Qz23 Qz18 Qzddf Qz5d5 Qzd5d Qz81 Qz8b8 Qzcda Qz54 Qza9f Qz679 Qzde0 Qz5 Qz1e Qz8f2 Qz6a5 Qzce0 Qz159 Qz8c5 Qzce1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent guest_table.
Import lemmas.
Import alignment.
Import Qz2cde Qz2ce2 Qz2ce3 Qz2ab3 Qz2c4d Qz2c50 Qz1778 Qz176a Qzc0b Qz44f.
Local Opaque guest_table.
Import Qz2ac Qz2ce6 Qz2085 Qz1400 Qz1f4c Qzcc1 Qz2ab4 Qz180a Qzcb8 Qz16a0 Qz13ac Qz1051 Qzd52.
Import Qz2ce7 Qz2ceb Qz2cea Qz3b7 Qz3ab Qze3 Qz8cc.
Import Qz2cec Qz2ced Qz20f4 Qz3b4 Qz4a.
Theorem first_beacon_band_after after input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->system_call_entry beacon_args b sys ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->
initial_block_tables sys bs ->outer_seed sys bs tab ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
system_builder_geometry sys bs tx arr buf floor ->
w2n cell+8<=w2n bs ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
band_frame sys after bs tab log buf /\band_snapshot after bs buf.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo Cell Here.
destruct(first_beacon_band_route input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret
D At Entry Sys U P Time Run Pair Init Seed J Geo)as(c & z & msg & Visit & Name & _ & End & _ & Prefix & Snap).
destruct(system_output_ancestor start sys (function_body guestFn_process_unchecked_system_transaction)
(evaluate_decls_functions _ guestAst s0 D) eq_refl eq_refl Sys)as(out & Out & Site).
pose proof(band_opening_words input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out Site U P Time Run Pair Cell c after msg Visit Name Here)as Keep.
destruct Geo as[_ _ Key Bound _ _ _].
destruct Seed as(_ & _ & Bt & Tk).
split.
- apply(band_frame_trans sys c after bs tab log buf Prefix).
intros x P0;pose proof(w2n_lt msg);apply Keep;destruct P0 as[A|[-> | -> ]];try rewrite frame_slot_offset by lia;lia.
- intros t W;apply Snap;intros x A C;rewrite(W x A C);apply Keep;lia.
Qed.
End Qz2cee.

Module Qz2cef.
Import Qz31b Qz2ac Qz2329 Qz232d Qz1393.
Import Qz23 Qz450.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qzd62 Qz8b7 Qz5d5 Qz1c3 Qz3b4 Qz1da Qz1 Qze3 Qz54 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Import Qz17c Qz8f2 Qzcca Qz6ad Qz6ac Qzcb8 Qz1c6 Qz1f4c.
Import Qzd52.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma beacon_journal_band args sys log input ctxt s0 k b lower bo arr pl rows n bs cell be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->
FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
system_call_entry args b sys ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
w2n log+journal_bytes<=w2n(be+n2w 32)%w.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
destruct(block_entry_word start b lower M (declaration_base _ _ _ D) U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env & hpE & Be & Hp & Room & _ & Loc).
rewrite BeB,Be in Name;injection Name as <-.
intros (vs & fn & ls & rt & _ & _ & Es) Root.
intros J.
assert(Gsys:globals sys=globals b)by(rewrite Es;reflexivity).
rewrite Gsys in J.
destruct location_keys_checked as(_ & CJ & _).
rewrite(proj2(reached_keeps_key _ _ CJ _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "journal")after_init_name exec_call=true)ToB))in J.
exact(proj1(proj2(proj2(proj2(proj2 Loc))))_ J).
Qed.
End Qz2cef.

Module Qz2cf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz2c98 Qz2c4e Qz2c4f Qz2ab3 Qz2c4d Qz3 Qz1 Qze0b Qze2a Qze41 Qzd62 Qz44f Qz23 Qzd52 Qz12bc Qz12de Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz621 Qze25 Qze1e Qz81 Qz8b8 Qz54 Qzd66 Qze3 Qzf0d Qz5 Qz1e Qz9a6 Qz8f2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem guard_delegated_code input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first outer buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval (band_owns base bs buf) key stop in
message_tables_owning warmed bs tx msg fence first owns ->lookup_handles warmed bs pl rows n bo arr tx log builder msg fence first ->lookup_key warmed bs tx key ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
outer_seed warmed bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n buf ->w2n buf<=w2n tx ->
evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns /\band_frame warmed post bs outer log buf.
Proof.
intros D start Sys Active At U P Time base owns G (Ix & Oh) Mode Order Floor K Al Gap Seed Low Bound EndBuf Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(dispatch_ext_code_words input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl(or_introl O)) D Sys Active (reached_trans _ _ _ _ _ _ At Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop (band_owns base bs buf) Al Gap) Call)as(End & Keep)end.

lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Active(reached_trans _ _ _ _ _ _ At Entry))as V.
assert(Te:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ V)as T;rewrite Call in T;cbn[snd]in T;lia. }
pose proof(lookup_indexes_data warmed ex bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(Pre:band_state warmed bs tx msg fence first base outer log buf ex).
{ split;[apply seed_owned_runtime_tables;exact(narrow_message_tables ex bs tx msg fence first owns _ (fun b n O=>or_introl O) G)|intros x _;reflexivity]. }
pose proof(lookup_code_band input ctxt s0 k sys ex ef val lower warmed base outer buf bs pl rows n bo arr tx log builder msg fence first key
D Sys V U P Te Floor Low ltac:(lia) Seed ltac:(lia) EndBuf Pre
(proj1 I)(proj1(proj2 I))(proj2(proj2 I)) Order eq_refl
(lookup_key_data warmed ex bs tx key Mode eq_refl eq_refl eq_refl) Call)as Kept.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|exact(proj2 Kept)]]]].
Qed.
End Qz2cf0.

Module Qz2cf1.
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
Import Qz4f5 Qz2ab3 Qz2c4d Qzd4 Qz4e8 Qze27 Qze09 Qze08 Qze29 Qz4a Qzde Qz18 Qzab4 Qz2ac Qz5d5 Qz621 Qze1 Qze1e Qz81 Qz479 Qz60c Qzd66 Qz56 Qze3 Qz5 Qz1e Qz8f2 Qz159.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import asm.
Import panLang.
Local Opaque guest_table guestAst.

Lemma guard_tail_word {F}(s:state 64 F)bs tx msg fence first owns outer log buf a:
message_tables_owning s bs tx msg fence first owns ->outer_seed s bs outer ->
w2n(block_key_address bs)<=w2n buf ->w2n buf<=w2n tx ->protected_band bs outer log buf a ->
forall hp,heap_ptr_at s hp ->w2n a+8<=w2n hp /\forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w.
Proof.
intros(h & os & fs & ws & H & _ & _ & B & T & Fm & M & Top & _) (_ & _ & Bt & Tk) L U W hp P.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
pose proof(w2n_lt h).
assert(Fit:w2n a+8<=w2n tx)by(destruct W as[C|[-> | -> ]];try rewrite frame_slot_offset by lia;lia).
split;[lia|intros off I Eq;apply(f_equal w2n)in Eq].
assert(off<=168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Theorem band_delegated_result_tables {F}(en s t:state 64 F)child bs tx msg fence first owns outer log buf:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_result_tail,s)=(None,t) ->
outer_seed s bs outer ->w2n(block_key_address bs)<=w2n buf ->w2n buf<=w2n tx ->band_frame s t bs outer log buf.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).

intros Seed Low High a W.
destruct(guard_tail_word s bs tx msg fence first owns outer log buf a G Seed Low High W hp Ptr)as(Fit & Away).
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a (memory s a) M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.

Theorem band_finished_dispatch_tables {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv outer log buf:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
outer_seed s bs outer ->w2n(block_key_address bs)<=w2n buf ->w2n buf<=w2n tx ->band_frame s t bs outer log buf.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).

intros Seed Low High a W.
destruct(guard_tail_word s bs tx msg fence first owns outer log buf a G Seed Low High W hp Ptr)as(Fit & Away).
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I).
Qed.
End Qz2cf1.

Module Qz2cf2.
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
Import Qz1c6 Qz2ab3 Qz6aa Qzd4 Qz3 Qz1 Qze0b Qz4a Qz184 Qz18 Qz54 Qzd66 Qz679 Qzefe Qz1829 Qze99 Qzf0d Qz5 Qz670 Qzc08 Qz6a5 Qz149 Qzd3 Qzd60 Qze0c.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.

Lemma guard_set_peer {F}(s t:state 64 F)bs tx msg fence first addr key value ret tab owns:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
gas_cell s msg 152=Word addr ->
has_word s(strlit "t")addr ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
outer_seed s bs tab ->gas_cell t tab 56=gas_cell s tab 56.
Proof.
intros M (hp & old & fresh & warm & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot ArgD Key Val Run (Outer & _ & Bt & Tk).
destruct(row_binding_member s msg _ _ (Build_record_table 152 20 24 4) Warm (or_introl eq_refl))as(pre & r & post & WarmEq & ((_ & Dptr) & _)).
change(gas_cell s msg 152=Word(table_address r))in Dptr;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(reusable_set_segment s t hp r key value ret (proj1(proj1 Gr r It)) H Max M ArgD Key Val Run)as Keep.
destruct(List.Forall2_app_inv_l _ _ Block)as(prefix & tail & Pre & Last & Eold).
destruct(row_binding_member s bs block_rows prefix (Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & Eq0 & ((_ & Qs) & _)).
change(gas_cell s bs 32=Word(table_address q))in Qs.
assert(Addr:table_address q=tab)by congruence.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq0;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
assert(Seg:instance_segments q tab 88)by(left;auto).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str tab 88 Seg)as(Low & Size & End).
exact(Keep tab 88 (tab+n2w 56)%w Low Size End (proj1(apart_as_segments _ _)Peer tab 88 Seg)
ltac:(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)).
Qed.

Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst guest_table evaluate.

Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Theorem guard_warm_peer {F}(s t:state 64 F)child tab key bs tx msg fence first owns outer:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->

evaluate(delegated_warm,s)=(None,t) ->outer_seed s bs outer ->gas_cell t outer 56=gas_cell s outer 56.
Proof.
intros M K Ev (D & Slot) MsgSlot G Run Seed.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(returning_sequence warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:state_frame z=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.

change(gas_cell(state_frame t)outer 56=gas_cell s outer 56);rewrite Outer,EndFrame,Inner.
exact(guard_set_peer setter_entry fin bs tx msg fence first tab key (n2w 1) rv outer owns M
(seed_owned_runtime_tables setter_entry _ _ _ _ _ _ G) MsgSlot eq_refl eq_refl eq_refl SetCall Seed).
Qed.
End Qz2cf2.

Module Qz2cf3.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd65 Qz662 Qz2c50 Qz2cf2 Qz2ab3 Qz2c4d Qzd4 Qz3 Qz1 Qze0b Qz1b87 Qzaa3 Qze0a Qz1b84 Qz4a Qzde Qz12bc Qz184 Qz12de Qz1300 Qz18 Qzddc Qz12fe Qz2ac Qz1b77 Qze1f Qz1c Qze25 Qz81 Qz54 Qz1620 Qzd66 Qz679 Qze97 Qz5 Qz670 Qz9a6 Qz8f2 Qz159 Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst guest_table evaluate.

Lemma guard_word {F}(s:state 64 F)bs outer log buf child:
outer_seed s bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n buf<=scratchStart ->
w2n log<=w2n buf ->frame_record child ->
forall x,protected_band bs outer log buf x ->
x<>(child+n2w 64)%w /\x<>(child+n2w 184)%w.
Proof.
intros(_ & _ & Bt & Tk) L B Lb (Lo & Hi & _) x W.
change scratchEnd with 2965299200 in Hi.
assert(Fit:w2n x+8<=scratchStart).
{ destruct W as[C|[-> | -> ]];try rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);lia. }
split;intros E;rewrite E,frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem guard_warming_band {F}(copied last:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first owns outer buf:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
(forall base len,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->lookup_handles copied bs pl rows n bo arr tx log builder msg fence first ->lookup_key copied bs tx key ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->

outer_seed copied bs outer ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=scratchStart ->
owns(block_key_address bs)(receipt_region_size (block_key_address bs)(band_end buf)) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\(lookup_handles warmed bs pl rows n bo arr tx log builder msg fence first /\lookup_key warmed bs tx key) /\message_tables_owning warmed bs tx msg fence first owns /\band_frame copied warmed bs outer log buf.
Proof.
intros M Fr K Ev Slot Msg G Cover I0 Mode Bs Tx Reg Fit Query Seed Gap B Lb Bh Band Run;pose proof(reached_root dispatch_copy_rest copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ (proj1 M) Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
pose proof(lookup_handles_data copied mid bs pl rows n bo arr tx log builder msg fence first I0 Data Dom Byte)as Im.
pose proof(lookup_key_data copied mid bs tx key Mode Data Dom Byte)as Km0.
assert(Km:has_word mid(strlit "daddr")key)by(unfold mid,restored_bindings,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:leaf_table_slot mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold gas_cell;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:gas_cell mid msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:message_tables_owning mid bs tx msg fence first owns).
{ refine(owned_message_tables_frame copied mid bs tx msg fence first owns h h G Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(seq_done _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(paid_message_tables mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold has_word;rewrite Nm;exact Km|split;[exact(fee_lookup_handles mid warmed child 100 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Branch)|split;[exact Gw|]]].

intros x W;destruct(guard_word copied bs outer log buf child Seed Gap Bh Lb Fr x W)as(X & Y).
destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_ & _ & Paid);now rewrite(Paid x X Y),Mem.
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(paid_message_tables mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_message_words paid warmed child tab key bs tx msg fence first owns (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & Keep).
split;[unfold has_word;rewrite Nw;exact Kp|split;[|split;[exact Gw|]]].
{ destruct(fee_lookup_handles mid paid child 3000 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Fee)as(Ip & Mp).
exact(delegated_warm_lookup_handles paid warmed child tab key bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Ip Mp (seed_runtime_message warmed bs pl rows n bo arr tx log builder msg fence first (narrow_message_tables warmed bs tx msg fence first owns _ Cover Gw)) Warm). }

assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
assert(Bp:band_frame copied paid bs outer log buf).
{ intros x W;destruct(guard_word copied bs outer log buf child Seed Gap Bh Lb Fr x W)as(X & Y).
destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_ & _ & Paid);now rewrite(Paid x X Y),Mem. }
apply(band_frame_trans copied paid warmed bs outer log buf Bp).
pose proof(guard_warm_peer paid warmed child tab key bs tx msg fence first owns outer
(mapped_preserved _ _ _ _ Fee Mm) Kp Ep Sp Vp Gp Warm (band_outer _ _ _ _ _ _ Seed Bp))as Peer.
intros x [W|[-> | -> ]].
+ apply Keep;left;exists(block_key_address bs),(receipt_region_size(block_key_address bs)(band_end buf)).
split;[exact Band|unfold contained_word,receipt_region_size;pose proof(band_end_exact buf B);lia].
+ apply Keep;left;exists bs,80;split;[exact Bs|].
destruct Seed as(_ & _ & Bt & Tk);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);lia.
+ exact Peer.
Qed.
End Qz2cf3.

Module Qz2cf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz2c50 Qz2cf0 Qz2cf1 Qz2cf3 Qz2c4e Qz2ab3 Qz2c4d Qzd4 Qz3 Qz4e8 Qz1b83 Qze11 Qze2a Qze27 Qze09 Qz450 Qzd62 Qze23 Qze29 Qz44f Qzde Qze50 Qz23 Qzd52 Qz184 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz3d2 Qze01 Qz621 Qze25 Qz81 Qz8b8 Qz54 Qzd66 Qzdc9 Qze3 Qz5 Qz1e Qz8f2 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem beacon_band_guard input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first outer buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->gas_cell en child 112=Word msg ->

message_warm_handle gate child msg ->frame_record child ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let band:=band_owns base bs buf in
message_tables_owning gate bs tx msg fence first band ->lookup_handles gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
outer_seed gate bs outer ->w2n(block_key_address bs)+64<=w2n log ->128<=w2n buf ->w2n log+journal_bytes<=w2n buf ->w2n buf<=w2n tx ->
evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,ended) ->
message_tables_owning ended bs tx msg fence first band /\band_frame gate ended bs outer log buf.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Handle Fr base band G Ig Order Floor Seed Low Big Bound High Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Entry Guard)))as M.

pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:band fence(w2n first-w2n fence))by(left;right;auto).
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry Guard))as C;rewrite Run in C;cbn[snd]in C;lia).

assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->
evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
message_tables_owning u bs tx msg fence first band ->band_frame gate u bs outer log buf ->
message_tables_owning ended bs tx msg fence first band /\band_frame gate ended bs outer log buf).
{ intros u V E Gu Bu;split.
- exact(finished_dispatch_tables start en u ended lower child bs tx msg fence first band rv Ms (declaration_base _ _ _ D) U P Root Ev0 Cells Fr Link V Reg Gu E Tm).
- apply(band_frame_trans gate u ended bs outer log buf Bu).
exact(band_finished_dispatch_tables start en u ended lower child bs tx msg fence first band rv outer log buf Ms (declaration_base _ _ _ D) U P Root Ev0 Cells Fr Link V Reg Gu E Tm (band_outer _ _ _ _ _ _ Seed Bu) ltac:(lia) High). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first band M G Run)as[Skip|(end_arm & key & stop & copied & last & At & Tail & Exit & Key & (Al & Gap & Obs) & Gc & Same)].
{ destruct Skip as(_ & Next & End);exact(Finish gate (reached_trans _ _ _ _ _ _ Guard Next) End G (fun _ _=>eq_refl)). }
pose proof(path_mapped _ _ _ _ M At)as Mc.
set(owns:=add_interval band key stop).
assert(Cover:forall b n,base b n ->owns b n)by(intros;left;now left).
destruct(copied_guard_lookup gate copied bs pl rows n bo arr tx log builder msg fence first key stop Ig
(narrow_message_tables copied bs tx msg fence first owns base Cover Gc) Obs Al Gap ltac:(now rewrite(proj2 Mc),(proj2 M))(Qze50.reached_byte_order _ _ _ _ At))as(Ic & Mode).
pose proof Obs as(Ptr & _ & Keep).
assert(Bc:band_frame gate copied bs outer log buf).
{ intros x W;apply Keep;left;exact(proj1(guard_tail_word gate bs tx msg fence first band outer log buf x G Seed ltac:(lia) High W key Ptr)). }
pose proof(band_outer _ _ _ _ _ _ Seed Bc)as Sc.
destruct(copied_warm_handle gate copied child bs tx msg fence first band key stop Fr G Handle Obs)as(tab & Ec & Slot & Msg).
assert(Sl:leaf_table_slot copied child 168 tab)by(split;[apply(scalar_frame_access copied child 168 Mc Fr);[lia|reflexivity]|exact Slot]).
pose proof G as(h & _ & _ & _ & H & _ & Hi & _ & T & Fm & Fst & Top & _).
change(w2n heap_limit)with scratchStart in Hi.
destruct(guard_warming_band copied last child tab key bs pl rows n bo arr tx log builder msg fence first owns outer buf Mc Fr Key Ec Sl Msg Gc Cover Ic Mode
ltac:(apply Cover;left;left;left;auto) ltac:(apply Cover;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia)
(allocated_message_query key stop band Al Gap) Sc Low Big ltac:(lia) ltac:(lia) ltac:(left;right;auto) Tail)
as(warmed & fin & W & End & Back & Kw & (Iw & Mw) & Gw & Bw).
pose proof(reached_trans _ _ _ _ _ _ At W)as Path.
destruct(guard_delegated_code input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first outer buf
D Sys Entry (reached_trans _ _ _ _ _ _ Guard Path) U P Time Gw Iw Mw Order Floor Kw Al Gap
(band_outer _ _ _ _ _ _ Sc Bw) Low Bound High End)as(post & z & Stores & Done & Eq & Gz & Bp).
pose proof(reached_trans _ _ _ _ _ _ Guard(reached_trans _ _ _ _ _ _ Path Stores))as Pub.
pose proof(band_outer _ _ _ _ _ _ (band_outer _ _ _ _ _ _ Sc Bw) Bp)as Sp.
pose proof(delegated_result_tables en post z child bs tx msg fence first owns Me Ev0 Cells Fr Link Pub (or_introl Reg) Gz Done)as Gend.
pose proof(band_delegated_result_tables en post z child bs tx msg fence first owns outer log buf Me Ev0 Cells Fr Link Pub (or_introl Reg) Gz Done Sp ltac:(lia) High)as Bz.
destruct Same as(Next & EndArm).
assert(Fz:state_frame end_arm=state_frame z)by(now rewrite Exit,Back,Eq).
apply(Finish end_arm (reached_trans _ _ _ _ _ _ Guard Next) EndArm).
- change(message_tables_owning(state_frame end_arm)bs tx msg fence first band);rewrite Fz.
exact(narrow_message_tables z bs tx msg fence first owns band (fun b l O=>or_introl O) Gend).
- change(band_frame gate(state_frame end_arm)bs outer log buf);rewrite Fz.
exact(band_frame_trans _ _ _ _ _ _ _ Bc(band_frame_trans _ _ _ _ _ _ _ Bw(band_frame_trans _ _ _ _ _ _ _ Bp Bz))).
Qed.
End Qz2cf4.

Module Qz2cf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21ca Qzcb8 Qz3 Qz127e Qzdf7 Qz5d5 Qze1 Qz26ea Qz81 Qz129a Qz54 Qzd66 Qz3b4 Qze3 Qz5 Qz1e Qz8f2 Qz13d3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem beacon_open_indexes input ctxt s0 k b sys fin lower rv after bs0 tx0 msg0 fence0 first0 owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->
reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys process_child_tail after ->
message_tables_owning after bs0 tx0 msg0 fence0 first0 owns ->
storage_key_order bs0 tx0 /\linked_code_cache after tx0(block_key_address bs0) /\read_indexes after bs0 tx0.
Proof.
intros D start At Entry Frame U P Ord SysRun After G0.
pose proof(evaluate_clock _ _ _ _ SysRun)as Clock.
destruct(beacon_rows_at_entry input ctxt s0 k b sys lower D At Entry Frame ltac:(lia) U P)
as(bo & arr & pl & rows & n & bs & Input & Journal & Rows).
destruct(Rows fin rv SysRun Ord)as(en & last & child & m & te & before & returned & out & tx & log & builder & operand & InitialGas & Credit & Target & CodeAtOpen & Test & Site & Run & (Ch & Name) & Layout & Packet & Link & Empty & (Order & Floor) & Block & (fence & first & G & Ix & hp & other & Hp & Linked & Links & (a & z & Both & LA & LB) & Sa & Sb) & (Inputs & Handle) & Inc).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as Sys.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Sys)as C.
assert(en=after)by(eapply unique_system_preparation;[exact C|eapply reached_trans;[exact Site|apply child_tail_preparation_site]|eapply reached_trans;[exact After|apply child_tail_preparation_site]]).

subst en.
destruct Block as(_ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct G0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
destruct Ix as((_ & Cache & Idx) & _);exact(conj Order(conj Cache Idx)).
Qed.
End Qz2cf5.

Module Qz2cf6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1c3 Qzdfe Qz8b7 Qzd4 Qz3 Qz1 Qz5c0 Qz450 Qzd62 Qz176d Qz4a Qz23 Qz18 Qz3b5 Qz3b7 Qzdbd Qz2ac Qz5d5 Qz16a0 Qz2796 Qzef Qze1 Qz26ea Qz81 Qz8b8 Qzdbf Qzd75 Qzbfc Qz3b4 Qze3 Qz5 Qz1e Qzdfc Qzddd Qz13d3 Qz1691 Qz2791 Qz2793.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

(* Identify the actual system preparation reached after the wrapper's
   packet allocation and the opening of the root frame. *)
Import Qz13ac Qz8af Qze11 Qz1527 Qz1c6 Qz1526 Qz8c7 Qz2b4d Qz129f Qz177b Qz670 Qz1765.
Theorem band_opening_inputs input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
forall actual,reached body sys process_child_tail actual ->
exists frame msg te tx log buf fence first floor,
has_word actual(strlit "msg")msg /\opened_child_layout actual frame /\gas_cell actual frame 112=panSem.Word msg /\
empty_message actual msg te /\message_warm_handle actual frame msg /\system_recipient_inputs actual msg bs /\
active_message_tables actual bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
transaction_fields_after_record actual tx /\system_builder_geometry sys bs tx arr buf floor /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & AddrFit & LogFit & FZero & FJ & FCap & FSlot & FLeaf & FRoots) & JournalName & TxW & HdMsg &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
intros actual Here.
assert(Cs:code sys=guest_table)by exact(path_code _ _ (proj1 M) _ _ At).
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_packet_reservation_txr wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame_pair call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots))))))) R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Span96 & Reservation & Pc & Finish & TxKeep).
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
pose proof(reached_trans _ _ _ _ _ _ E Process)as Psite.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Psite)as T;rewrite Run,Body in T;cbn[snd]in T;lia. }
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args b ls sh C0 S0 A E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_before_message_pair_rollback input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence)
(add_interval owns packet top) address D Un Pn (fun b len Own=>or_introl Own)
(reached_trans _ _ _ _ _ _ At Psite) Name Empty Reservation Recipients Pc Preserved Body BodyTime)
as(after & tailfin & _ & TailAt & _ & _ & _ & _ & NameA & Layout & _ & LinkOpened & EnvOpened & HandleOpened & RecipientOpened & _ & Owned & _ & _ & _ & Below).
assert(actual=after)by(eapply unique_system_preparation;[exact Cs|eapply reached_trans;[exact Here|apply child_tail_preparation_site]|exact(reached_trans _ _ _ _ _ _ Psite(reached_trans _ _ _ _ _ _ TailAt(child_tail_preparation_site after)))]).

subst actual.
exists frame,msg,te,tx,log,buf,fence,first,floor.
split;[exact NameA|split;[exact Layout|split;[exact LinkOpened|split;[exact EnvOpened|split;[exact HandleOpened|split;[exact RecipientOpened|]]]]]].
pose proof Owned as(hp & os & fs & ws & HOpened & AlOpened & Max & BT & TF & FM & MF & FH & B0Opened & Ts & _).
split.
- destruct Owned as(hO & oO & fO & wO & Hs & AOpened & Cap & Sh & Tx & Fm & Mf & Fh & Bs0 & Ts0Opened & Bl & Tr & Wa & (Each & Aside) & ND & Bounds).
exists hO,oO,fO,wO;split;[exact Hs|split;[exact AOpened|split;[exact Cap|split;[exact Sh|split;[exact Tx|split;[exact Fm|split;[exact Mf|split;[exact Fh|split;[exact Bs0|split;[exact Ts0Opened|split;[exact Bl|split;[exact Tr|split;[exact Wa|]]]]]]]]]]]]].
split;[split;[|exact Aside]|split;[exact ND|intros;apply Bounds;now left]].
intros qO IO;destruct(Each qO IO)as(Rdy & Apart);split;[assumption|].
intros bO lenO dO n0 OOpened Seg;exact(Apart bO lenO dO n0 (or_introl OOpened) Seg).
- split;[|exact(conj Builder JournalName)].
rewrite sys_shape in Run,At.
destruct(returning_sequence Qz8c7.fresh_tx_call sys_rest sys fin rv eq_refl Run)as(mO & FreshO & _).
assert(VisitOpened:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact At|apply seq_left_run]. }
destruct(returning_fresh_transaction_fields_after_record start sys mO M Base VisitOpened FreshO)as(tx0 & Ts0Opened & FieldsO).
destruct ts_checks as(_ & _ & _ & _ & _ & _ & Mt & Mb & _).
rewrite(proj2(ts_kept_after_fresh sys mO after process_child_tail Cs FreshO
(reached_trans _ _ _ _ _ _ Psite TailAt)(or_intror(conj Mt Mb)))),Ts0Opened in Ts;injection Ts as <-.
apply(transaction_field_floor_frame mO after tx0 FieldsO);intros spec IO;pose proof(tx_record_offsets spec IO).
unfold gas_cell;pose proof(w2n_lt hp);rewrite Below by(rewrite frame_slot_offset by lia;lia).
rewrite(table_older_words _ _ _ _ Prefix)by(rewrite frame_slot_offset by lia;lia).
apply(TxW mO FreshO);left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2cf6.

Module Qz2cf7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzdfe Qzd4 Qz4e8 Qze11 Qze17 Qz4a Qzde Qze77 Qz7ca Qz184 Qz18 Qz1da Qzddc Qz36d Qz8af Qze44 Qzdbd Qz2ac Qz5d5 Qz10 Qz3d2 Qze01 Qz621 Qz26ea Qz81 Qz54 Qzd66 Qz3b4 Qze3 Qz5 Qzd0e Qz1e Qzc Qz159 Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import SourceSemantics Parameters.

Lemma band_normal_prepare {F}(start s post:state 64 F) lower child msg te bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_child_tail s ->lower<=clock post ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(preparation,s)=(None,post) ->
memory post=memory s \/
exists dispatch ended val,
reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome false val,ended) /\
memory dispatch=memory s /\globals dispatch=globals s /\memory post=memory ended /\
handler_frame_cells child /\frame_record child /\leaf_table_slot dispatch child 112 msg /\
message_warm_handle dispatch child msg /\system_recipient_inputs dispatch msg bs /\
message_tables_owning dispatch bs tx msg fence first owns /\dispatch_order dispatch(child+n2w 168)%w.
Proof.
intros M0 Base U P Here Time Layout Link (Size & Gap & Env & Zero) Inputs Handle Warm Run.
pose proof Layout as(Rec & Ev & _).
pose proof(path_mapped _ _ _ _ M0 Here)as M.
destruct(source_work_total statement_steps preparation s)as(work & W).
destruct(normal_preparation_mapped_trace s post work (proj1 M) Run W)
as[(Data & _)|(depth & finish & rv & j & _ & Eq & PrepRun & _ & Data & _ & _ & Visit)].
{ left;exact(f_equal fst Data). }
right;pose proof(child_tail_preparation_site s)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
destruct(empty_depth_finished_dispatch false depth finish child msg te rv (proj1 Md) Ed Dom L E Z PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof Warm as(hp & old & fresh & warm & Ptr & Align & Hi & _).
assert(Top:heap_ptr_at depth hp)by(unfold heap_ptr_at;now rewrite Globals).
pose proof(reached_domain _ _ _ _ Depth)as Domain.
pose proof(Qz7ca.reached_byte_order _ _ _ _ Depth)as Byte.

assert(WarmE:message_tables_owning dispatch bs tx msg fence first owns).
{ change(message_tables_owning(state_frame dispatch)bs tx msg fence first owns);rewrite Frame.
change(message_tables_owning depth bs tx msg fence first owns).
apply(owned_message_tables_frame s depth bs tx msg fence first owns hp hp Warm Ptr Top Align
(conj(N.le_refl _)Hi));[now rewrite Globals|now rewrite Globals|exact Domain|exact Byte|intros;now rewrite Mem]. }
assert(Ready:system_recipient_inputs dispatch msg bs).
{ change(system_recipient_inputs(state_frame dispatch)msg bs);rewrite Frame;change(system_recipient_inputs depth msg bs).
unfold system_recipient_inputs,gas_cell in *;now rewrite Mem. }
assert(WarmHandle:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg).
unfold message_warm_handle,gas_cell in *;now rewrite Globals,Mem. }
assert(DepthSlots:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }

exists dispatch,ended,val;split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[change(memory(state_frame dispatch)=memory s);now rewrite Frame|].
split;[change(globals(state_frame dispatch)=globals s);now rewrite Frame|].
split;[rewrite(f_equal fst Data:memory post=memory finish);change(memory(state_frame finish)=memory ended);now rewrite End|].
split;[exact DepthSlots|split;[exact Rec|]].
split.
{ change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom L). }
split;[exact WarmHandle|split;[exact Ready|split;[exact WarmE|]]].
pose proof(evaluate_clock _ _ _ _ Run)as Tick.
apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 Base U P
(reached_trans _ _ _ _ _ _ Here Prep)ltac:(lia) Layout Visit Eq At).
destruct(frame_record_room child Rec)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2cf7.

Module Qz2cf8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz662 Qz2c98 Qz2c4e Qz2c4f Qz2ab3 Qz2c4d Qzdfe Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qze31 Qze41 Qze05 Qz870 Qz3e4 Qze18 Qz44f Qz4a Qzde Qz23 Qz12cd Qzd52 Qz12bc Qz184 Qz1300 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qze01 Qz621 Qze1 Qz81 Qz8b8 Qz54 Qz55 Qz6f5 Qzd66 Qzdc9 Qze3 Qzf0d Qz5 Qz670 Qzd0e Qz1e Qz8f2 Qz8c4 Qzdc8 Qzd60.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Theorem band_recipient input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first outer buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->message_tables_owning en bs tx msg fence first(band_owns(message_table_regions bs pl rows n bo arr tx log builder fence first)bs buf) ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 168)%w ->
outer_seed en bs outer ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n buf ->w2n buf<=w2n tx ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
exists gate z,reached dispatch_body en delegation_guard_tail gate /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\
state_frame ended=state_frame z /\
message_tables_owning gate bs tx msg fence first(band_owns(message_table_regions bs pl rows n bo arr tx log builder fence first)bs buf) /\
lookup_handles gate bs pl rows n bo arr tx log builder msg fence first /\message_warm_handle gate child msg /\
band_frame en gate bs outer log buf.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs Handles G Order Floor Ord Seed Gap Bound EndBuf Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).

set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=band_owns base bs buf).
assert(Gx:message_tables_owning ex bs tx msg fence first owns)by(change(message_tables_owning(state_frame ex)bs tx msg fence first owns);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).

assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros cell Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit cell Owned)as(base0 & len & Cover & Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first owns (fun _ _ O=>or_introl O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) ltac:(intros x H;destruct(Q x H)as(d & l & O & C);exists d,l;exact(conj(or_introl O)C)) Call)as(Ge & Word).
assert(Fex:state_frame ex=state_frame en)by(now rewrite Frame,Eq).
destruct(lookup_handles_data en ex bs pl rows n bo arr tx log builder msg fence first Handles (f_equal (@memory_globals _)Fex)(f_equal (@memaddrs _ _)Fex)(f_equal (@be _ _)Fex))as(Ix & Ox).
pose proof(initialized_lookup_indexes input ctxt s0 k sys ex ef lower ptr val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Entry AtEx) U P Time Floor Ix Order Arg (low_lookup_key ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia)) Call)as Iy.
assert(Oy:ordered_message_handles ef bs msg).
{ assert(Keep:forall j,j+8<=176 ->load_table(memory ef)msg j=load_table(memory ex)msg j).
{ intros j Off;unfold load_table;rewrite Word;[reflexivity|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Ox. }

assert(Te:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry AtEx))as T;rewrite Call in T;cbn[snd]in T;lia. }
assert(Pre:band_state en bs tx msg fence first base outer log buf ex).
{ split;[apply seed_owned_runtime_tables;exact Gx|intros x _;exact(f_equal(fun f=>memory f x)Fex)]. }
pose proof(lookup_code_band input ctxt s0 k sys ex ef val lower en base outer buf bs pl rows n bo arr tx log builder msg fence first ptr
D Sys (reached_trans _ _ _ _ _ _ Entry AtEx) U P Te Floor Gap ltac:(lia) Seed ltac:(lia) EndBuf Pre
(proj1 Ix)(proj1(proj2 Ix))(proj2(proj2 Ix)) Order Arg
(low_lookup_key ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia)) Call)as Kept.
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
destruct(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)
as(gate & z & Gate & _ & Gp & R & Z).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Gate));exact Ev.
- split;unfold gas_cell;rewrite Obs;try assumption.
+ right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+ left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

assert(Eg:state_frame gate=state_frame ef)by(now rewrite Gp,FramePost).
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit,Z|]]].
split;[change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Eg;exact Ge|].
split;[exact(lookup_handles_data ef gate bs pl rows n bo arr tx log builder msg fence first (conj Iy Oy)(f_equal (@memory_globals _)Eg)(f_equal (@memaddrs _ _)Eg)(f_equal (@be _ _)Eg))|].
split;[exact Handle|exact(proj2(band_state_frame en ef gate bs tx msg fence first base outer log buf Eg Kept))].
Qed.
End Qz2cf8.

Module Qz2cf9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz2c50 Qz2cf4 Qz2cdc Qz2cf5 Qz2cf6 Qz2c4e Qz2cf7 Qz2cf8 Qz2cea Qz2ab3 Qz2c4d Qzcb8 Qz8b7 Qz20f4 Qz3 Qz1 Qz450 Qz44f Qz23 Qz12cd Qzd52 Qz7ca Qz127e Qz18 Qz1da Qz1765 Qz12fe Qz5d5 Qz16a0 Qze25 Qz81 Qz129a Qz54 Qz3b4 Qze3 Qze97 Qzf0d Qz5 Qz1e Qz8f2 Qz13ac Qz1c7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem beacon_band_prepared input ctxt s0 k b sys fin lower bs pl rows n bo arr cell rv after msg tx0 log buf floor0 tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail after ->has_word after(strlit "msg")msg ->message_warm_order after msg ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx0 arr buf floor0 ->
w2n sponge_frontier<=w2n bs ->88<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n buf ->
outer_seed after bs tab ->band_snapshot after bs buf ->
forall post,evaluate(preparation,after)=(None,post) ->lower<=clock post ->
band_frame after post bs tab log buf /\band_handoff post bs buf.
Proof.
intros D start Beacon Entry Frame U P Cut Run S Cell Here Name Warm J Geo Sponge Low Gap Bound Seed Snap post Eval Time.
pose proof(reached_trans _ _ _ _ _ _ Beacon Entry)as Sys.
destruct(system_output_ancestor start sys body (evaluate_decls_functions _ guestAst s0 D) eq_refl eq_refl Sys)as(out & Out & Site).
destruct(band_opening_inputs input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S Cell after Here)
as(child & m & te & tx & j & buf1 & fence & first & floor & Nm & Layout & Link & Empty & Handle & Input & G & Fields & Geo1 & J1).
unfold has_word in Name,Nm;rewrite Name in Nm;injection Nm as <-.
rewrite J in J1;injection J1 as <-.
pose proof(system_builder_key _ _ _ _ _ _ Geo1)as K1;rewrite(system_builder_key _ _ _ _ _ _ Geo)in K1;injection K1 as <-.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo1)as Bt.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo1)as Ab.
destruct(beacon_open_indexes input ctxt s0 k b sys fin lower rv after bs tx msg fence first _ D Beacon Entry Frame U P Cut Run Here G)as(Order & Cache & Idx).
set(base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof(add_band_ownership after bs tx msg fence first base buf G (conj Warm Fields)
ltac:(pose proof(proj1 Order);lia) ltac:(lia) ltac:(lia) (proj2(Snap after(fun _ _ _=>eq_refl))))as Plus.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args bd ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args bd ls sh C0 S0 A E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).

destruct(band_normal_prepare start after post lower child msg te bs tx fence first _ M (declaration_base _ _ _ D)
Un Pn (reached_trans _ _ _ _ _ _ Sys Here) Time Layout Link Empty Input Handle Plus Eval)
as[Skip|(en & ended & val & V & Call & Mem & Gl & Exit & Cells & Fr & Slot & Wh & Inputs & Ge & Ord)].
{ split;[intros x _;now rewrite Skip|].
intros t Keep;apply(runtime_band_handoff after bs tx msg fence first base buf
(seed_owned_runtime_tables after _ _ _ _ _ _ Plus) t);intros x H;now rewrite(Keep x H),Skip. }
pose proof(reached_domain _ _ _ _ V)as Dom;pose proof(Qz7ca.reached_byte_order _ _ _ _ V)as Byte.
assert(Ix:lookup_handles en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ split.
- split;[apply seed_runtime_message;exact(narrow_message_tables en bs tx msg fence first (band_owns base bs buf) base (fun b n O=>or_introl O) Ge)|].
exact(conj(linked_cache_frame after en _ _ Cache Gl Dom Byte Mem)(read_indexes_data after en _ _ Idx Gl Dom Byte Mem)).
- destruct G as(h & os & fs & ws & _ & _ & _ & B & T & Fm & _).
destruct Warm as(W1 & W2);unfold ordered_message_handles;rewrite Mem;split;lia. }
pose proof(reached_trans _ _ _ _ _ _ Here V)as Visit.
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
assert(Be:band_frame after en bs tab log buf)by(intros x _;now rewrite Mem).
destruct(band_recipient input ctxt s0 k sys en ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab buf
D Sys Visit U P T Cells Fr Slot Wh Inputs Ix Ge Order Sponge Ord (band_outer _ _ _ _ _ _ Seed Be) Gap Bound ltac:(lia) Call)
as(gate & z & At & R & Back & Gg & Ig & Hg & Bg).
pose proof(band_frame_trans _ _ _ _ _ _ _ Be Bg)as Before.
pose proof Wh as(_ & Ev & _).
destruct(beacon_band_guard input ctxt s0 k sys en gate z val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab buf
D Sys Visit At U P T Ev Cells (proj2 Slot) Hg Fr Gg Ig Order Sponge (band_outer _ _ _ _ _ _ Seed Before)
Gap ltac:(lia) Bound ltac:(lia) R)as(Gz & Bz).
assert(End:memory post=memory z)by(rewrite Exit;exact(f_equal (@memory _ _)Back)).
split.
- intros x W;rewrite End,(Bz x W);exact(Before x W).
- intros t Keep;apply(runtime_band_handoff z bs tx msg fence first base buf
(seed_owned_runtime_tables z _ _ _ _ _ _ Gz) t);intros x H;now rewrite(Keep x H),End.
Qed.
End Qz2cf9.

Module Qz2cfa.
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
Import Qz1c09 Qz1736 Qz182c Qz200d Qz184a Qz184b Qz2761 Qz8b7 Qzd4 Qz17c Qz1bc Qz1b4 Qz1281 Qz189a Qzd52 Qz133e Qzf46 Qzf Qz18 Qz1da Qz2ac Qz54 Qz2e4 Qz5 Qzc08 Qz159 Qzebc.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition cache_safe_row {F}(last:state 64 F) row:=
forall ws item,live_cache last ws item ->apart_from(instance_segments row)item.
Section Exit.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem beacon_exit_index endrun tailfin ret lower:
mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->
state_frame tailfin=state_frame endrun ->lower<=clock endrun ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
G x /\beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x /\joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)) ->
linked_block_index tailfin bs.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready.
destruct(terminal_root_iteration head endrun ret (proj1 Mh) Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Gx & Live & J).
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) mid).
{ eapply beacon_live_frame;[exact Frame|exact Live]. }
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit Before After Low Addr Epi)as(_ & _ & Replay & _).
pose proof(joint_to_reads (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ J)as Rx.
destruct(proj1(Replay(beacon_reads_frame (dec_clock x) mid bs tx msg Frame Rx)))as(_ & (_ & hp & item & P & (D & Cell) & R & W) & _).
pose proof(mapped_preserved _ _ _ _ Epi M)as Me.
apply(block_index_frame fin tailfin bs (eq_trans Exit End)).
pose proof(root_restore_memory ep fin Root)as Mem.
destruct(evaluate_invariants _ _ _ _ Root)as(Dom & _ & Byte & _).
exists hp,item;split.
- unfold heap_ptr_at.
assert(Key:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(run_keeps_key (strlit "heap_ptr")(fun _=>false)_ (root_finish,ep)(proj1 Me) _ _ _ Root).
- apply forallb_forall;intros row _;reflexivity.
- reflexivity. }
rewrite Key;exact P.
- split;[split;[now rewrite Dom|unfold gas_cell;now rewrite Mem]|exact(conj(truncate_row_data ep fin hp item Mem Dom Byte R)W)].
Qed.
End Exit.
End Qz2cfa.

Module Qz2cfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz6aa Qz8b7 Qzd4 Qzd62 Qz4a Qz1281 Qz139d Qzed2 Qzf0d Qz670 Qz6a5 Qz159 Qzd60 Qzeed.
Open Scope N_scope.

Import list.
Import extra.
Lemma publish_block_index {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet (stop:word 64):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
runtime_tables_owning s bs tx msg fence first owns ->
88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros owns (hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & Block & Tx & Warm & Group & _)
L B Packet End D Byte Keep Keys (h & item & P0 & (Domain & Cell) & R & W).
unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block In)as(pre & q & post & ListEq & Sq & _).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready & Apart).
assert(E:item=q).
{ apply(reusable_address_unique s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[account_index_table record_offset]in Q;congruence. }
subst item.
exists hp,q;split;[unfold heap_ptr_at;rewrite(Keys (strlit "heap_ptr") ltac:(cbn;tauto));exact H|split].
- split;[now rewrite D|].
unfold gas_cell;rewrite Keep;[exact Cell|].
intros i Hi Eq;apply(f_equal (@w2n 64))in Eq;pose proof(w2n_lt stop).
rewrite !frame_slot_offset in Eq by lia;lia.
- split;[|exact W].
apply(truncate_row_segments s t hp q R D Byte).
intros b len x Seg C;apply Keep;intros i Hi Eq;subst x.
pose proof(Apart packet (w2n stop-w2n packet)b len(or_intror(conj eq_refl eq_refl))Seg)as Gap.
unfold contained_word in C;unfold segment_apart in Gap.
rewrite frame_slot_offset in C by(pose proof(w2n_lt stop);lia);lia.
Qed.
End Qz2cfb.

Module Qz2cfc.
Import Qze2e.
Import Qz2511 Qz142d.
Import Qz1825 Qz1824 Qz1823 Qz44f.
Import Qz26d4.
Import Qz138e Qz2696 Qz22de.
Import Qz2698 Qz267a Qz266e Qz26eb.
Import Qz276a Qz1c09.
Import Qz275b Qz279b Qz279d.
Import Qz2758 Qz26ec.
Import Qz2757 Qz4a Qz11bd.
Import Qz279e Qz273e Qz2697.
Import Qz27a3 Qz889.
Import Qz2740 Qz17d3 Qz17d6.
Import Qz11d2 Qz1783.
Import Qz273a Qz27a4.
Import Qz2a70.
Import Qz22e0.
Import Qz31b Qz1822.
Import Qz1765 Qz129f.
Import Qz2470.
Import Qz20c4 Qz27dd.
Import Qz20b0.
Import Qz2091.
Import Qz133e Qz200d Qzf.
Import Qz2064.
Import Qz2a71 Qz1848 Qzf0c.
Import Qz1f4f.
Import Qz208f.
Import Qz208e.
Import Qz208d.
Import Qz208c.
Import Qz208b.
Import Qz1f4d Qz200e Qz1fc6.
Import Qz2089 Qz2085.
Import Qz2088.
Import Qz2087.
Import Qz2e5.
Import Qz1739 Qz2060 Qz205f Qz1be6 Qz1b4.
Import Qz205c Qz200f.
Import Qz1736 Qz2a72.
Import Qz181c Qz180d Qz11df Qz17c Qz1051 Qz107e.
Import Qz20f4 Qz2ab0 Qz2aaf.
Import Qz181f.
Import Qz2ab3 Qz176a Qz2ab5 Qz16a0.
Import Qz181e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qzd62 Qzd66 Qz8b7 Qzd78 Qz321 Qz5d5 Qz1c3 Qz5ff Qz3b4 Qzd4 Qz1da Qz1 Qz8b1 Qz54 Qz5 Qz3 Qz81 Qz1e.
Import Qz13ac.
Import Qz1f31 Qz2ab7 Qz21db.
Import Qz2aba Qz2abb Qz2982 Qz2988.
Import Qz2abc Qz2abd.
Import Qz2abe Qz2ac1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1691.
Import Qz278d Qz1da Qz321.
Import Qz1700 Qz16b3.
Import Qz2a72 Qz1684 Qz1b3 Qz1a9 Qz1bc Qz46c Qz1726.
Import Qz5.
Import Qz16a0 Qz3b4.
Import Qzcb8.
Import Qz2acf.
Import Qz17e7.
Import Qz17d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf0d Qz1e Qz54 Qz3 Qz81 Qz1c3.
Open Scope N_scope.
Import Qzd65 Qzd4 Qz8b7 Qzd62 Qz1 Qz5ff Qz1094 Qz628 Qz140e Qz81.
Import alignment.
Import Qz178e Qz170b Qz5d5.
Import panLang.
Import Qz178e.
Import Qz1032.
Import Qz159.

Import Qz181a Qz1812 Qz17e7 Qzf0d.
(* The builder account handoff with S1-S3 carried to the storage-tail entry (P2). *)

Import Qz271a.
Import Qz2763.
Import Qz13ac Qz5d5.
Import Qz1819.
Import list.
Import pan_commonProps.

Import Qz159.
Import Qz1394 Qzd65.
Import Qz1 Qz3 Qz81 Qzd4.
Import Qzf0d.
Import Qz8b7.
Import Base.
Import words alignment.
Import Qz3 Qz1 Qz54 Qz81 Qz159.


Import Qzd62 Qzd65.
Import Qz1e.
Import Qz170b Qz1094 Qz8b7.
Import Qz17e7.
Import Qz271f.


Import Qz181a Qzf0d.
Import Qz1778.
Import Qz1819 Qz178e.
Import Qz2763 Qz2766 Qz2114.
Import Qz271a Qzd4.
Import Qz2ab2 Qz1684 Qz1bc Qz1765 Qz17d6 Qz1394 Qz129f.
Import Qz1466.
Import Qz2b40 Qz5fe Qz5ff Qz13ac.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qz1c6 Qz2b51 Qz2b55.
(* The exact first system call chooses the builder input and the actual
   exit branch. In the raised arm no storage writer premise is required. *)
Import Qz173d Qz2ab5 Qze1 Qz1f4c Qzcc1 Qz1423 Qz2b56 Qz1393 Qz44f Qz18 Qz1e Qze3 Qz54 Qz2ac.
Import Qz23 Qz1751 Qz15af Qz1742 Qz181b Qz8b8.
Import Qz2b59 Qz450 Qz11de Qz2b54 Qz279b Qz279d Qz177b Qz8c5 Qz6a5 Qz4a Qz670.
Import Qz2b5a Qz11df Qz180b.
Import Qz205a Qz2a72.
(* Conditions on the chosen call, observed child, actual launch and
   storage scan. The history transaction is handled independently. *)
Import Qz20f9 Qz20f8 BBCopy Qz2b5b Qz2090 Qz1750 Qz2177 Qz2b5c Qz2178 Qz2170 Qz1682 Qz1576 Qz107e.
Import Qz2b5d Qz20b8.
Import Qz2b64 Qz1638 Qz20c4 Qz1.
Import Qz1f2e.

Import Qz21f6 Qz138d Qz189e Qz2b69 Qz2b6d Qz1f39 Qz21a8 Qz182c Qz2167 Qz20fd Qz20fc Qz20af Qz2064 Qz184b.
Import Qz21ab Qz21af Qz258a Qz258b Qz258c Qz258e Qz2591 Qz2592 Qz2593 Qz2b7f.
Import Qz1aac Qz2338 Qz2b80 Qz21b0 Qz266a Qz2b81 Qz266b Qz2b85 Qz2bb8.
Import Qz2bb9 Qz2bba Qz21ac Qz2515 Qz21ae Qz21ad.
Import Qz2989 Qz298a.
Import Qz2bbb Qz266d Qzdf7 Qz10d5.
Import Qz2bbe.
Import Qz289e Qz28c6 Qz2bc6 Qz289f Qz28aa Qz2bc9 Qz289d Qz20c8 Qz269b Qz20fa.
Definition dispatch_snapshot (start:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo (a:state 64 HostMemory.HostMemory):Prop:=
readable_launcher bs tx msg fence first a /\
log_packet_head a bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals a)evm_key_name=Some(ValWord kb) /\
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb.

Import Qz2bcb Qz275e Qz27cb.
Import Qz2bce Qz2bd4 Qz2951.
Import Qz2bd5 Qz29a4 Qz2998 Qz299e.
Import Qz2bc8 Qz2bd6 Qz27e7 Qz27f4 Qz27f5 Qz2814 Qz2815 Qz289c.
Lemma after_storage_cases n:List.In n after_balance_bytes ->~(160<=n<=164) ->n<>71 ->n<>84 ->n<>85 ->n<>255 ->~(n=244 \/n=250) ->~(n=241 \/n=242) ->(n=240 \/n=245).
Proof.
intros I No NS NL NW ND NQ NP;unfold after_balance_bytes in I;cbn[List.In]in *.
repeat destruct I as[<-|I];try contradiction;first [tauto|lia].
Qed.

Import Qz289d Qz28c0 Qz2bd7.
Import Qz28bf Qz28be Qz2bf0 Qz28c7 Qz2b6a.
Import Qz273b Qz273d.
Import Qz2c42 Qz2c4c Qz2bf2 Qz2bf7 Qz2769 Qz1bc.
Import Qzdef Qz2c65 Qz2c6b Qz2c75 Qz2c80 Qz2c8f Qz2c9a Qz2ca3 Qz2cbb Qz2cbf Qz2cc7 Qz2ccc Qz2cd7 Qz2ccb Qz2cd8 Qz2cd9 Qz2c5f Qz2c58 Qz2e5 Qz2c57 Qz2cda Qz2c4e Qz2cdd Qz19ce Qz2cee Qz2cea Qz8f2 Qz2cef Qz2c4d Qz2c50 Qzc0b Qzd52.
Import Qz2b68 Qz2cf9.
Import Qz2c41 Qz2cfa Qz2cfb Qz1281.
Import Qz2c3f.
Definition beacon_mark_cache (start sys:state 64 HostMemory.HostMemory) bs arr :=
exists before mark packet,reached sys_body sys system_incorporate_then_mark before /\
has_word before(strlit "out")packet /\evaluate(system_incorporate_call,before)=(None,mark) /\
mark_cache_ready start sys mark bs arr packet.

Theorem beacon_join_from_storage_words input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site beacon ->
has_word beacon(strlit "pl")pl ->system_call_entry beacon_args beacon sys ->
reached Qz1e.entry_call start sys_body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog beacon bo arr pl rows n bs cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n(block_key_address bs)+64<=w2n env ->w2n env+8<=w2n bo ->
(forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+journal_bytes<=w2n env) ->
prepared_early sys lower pl bo /\
(forall h z r,reached sys_body sys driver h ->evaluate(driver,h)=(Some(panSem.Return r),z) ->
forall a,driver_input_word h bs pl bo a ->memory z a=memory h a) /\
(beacon_mark_cache start sys bs arr /\joined_incorporation sys fin rv bs pl rows n bo arr cell /\linked_block_index fin bs /\
exists before mark,reached sys_body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_call,before)=(None,mark) /\
(forall a,scan_words start pl bo a ->memory mark a=memory before a)) /\
(pm_callbacks start sys lower (bo+n2w 24)%w /\pm_callbacks start sys lower (bo+n2w 32)%w) /\pm_callbacks start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(protected_beacon_cases input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell)
as(after & tailfin & child & msg & before & mark & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address &
AF & TA & Msg & Warm & Journal & At & Child & Tail & Name & Inc & Mark & End & Clock & Target & Geo & Fit & Len & Cases).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(beacon_caller_pair input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)
as(First & EntryFrame & Pair).
destruct(beacon_initial_block_rows input ctxt s0 k sys lower beacon sys bs pl rows n bo arr cell D Root Cut U P Beacon EntryFrame
(prior_withdrawal_catalog_pair_base sys bo arr pl rows n bs cell Pair))as(Low & Initial & _).
destruct(initial_outer_seed sys bs arr Low Initial)as(Rows & tab & Empty).
destruct(first_beacon_band_after after input ctxt s0 k beacon sys fin lower bs bo arr pl rows n cell tx log buf tab floor rv
D Beacon Entry Root U P Time Run Pair Initial Empty Journal Geo Cell At)as(InitBand & BandSnap).
destruct Cases as
(launch & launched & head & endrun & ret & Visit & Call & Quiet & Active & Group & Head & Drive & E & Seed & HeadGroup & Joint & (Placed & BufHead & Place & (Aligned & RootFields) & SlotHead) & Orders & Marks & TimeH & Packets & Restore & Build).
pose proof(beacon_seed_reads input ctxt s0 k beacon sys fin rv lower bs tx msg fence first _ head D Beacon First EntryFrame U P Run Time
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) (proj1 Joint) BufHead SlotHead)as ReadSeed.
assert(Mstart:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Mstart Root)as Msys.
pose proof(path_mapped _ _ _ _ Msys At)as Ma.
pose proof(path_mapped _ _ _ _ Ma Visit)as Ml.
pose proof(path_mapped _ _ _ _ Ml Head)as Mh.
pose proof(beacon_read_prefix head lower bs pl rows n bo arr tx log buf msg fence first packet address
Mh Placed (proj1 Orders) BufHead Packets ReadSeed)as SeededReads.
pose proof(remaining_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first input ctxt s0 k head lower
D (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))))as ToSteps.
pose (ReadHead:=fun residual=>SeededReads(ToSteps residual)).
assert(Fences:w2n pl+64<=w2n fence /\w2n bo+72<=w2n fence).
{ pose proof Prior as((_ & _ & PL & _) & (idx & h & key & j & hdr & t0 & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
pose proof(proj1 Joint)as(_ & _ & _ & _ & _ & _ & _ & BT & TX & _).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);lia. }
destruct(system_output_ancestor start sys sys_body (evaluate_decls_functions _ guestAst s0 D) eq_refl eq_refl Root)
as(out & Out & Site).
assert(B80:w2n bs+80<=w2n log)by exact(system_bs_before_log input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log
D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_ & Addr & AfterLog & _).
assert(LogLow:88<=w2n log)by(pose proof Prior as((_ & PLow & PL & _) & _);lia).
pose (Inv:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory)).
pose (Live:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Seen.
pose proof(prior_withdrawal_catalog_pair_base _ _ _ _ _ _ _ _ Pair)as((SysBs & _) & _).
pose proof(packet_system_key input ctxt s0 k sys lower bs log D Root Cut U P SysBs Journal)as KeyGap.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
pose proof(canonical_driver_meter input ctxt s0 k beacon sys fin lower rv head D Beacon Entry Root U P Time Run
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Meter.
assert(CutHead:lower<=clock head)by(pose proof(evaluate_clock _ _ _ _ Drive);lia).
pose proof(beacon_packet_seed input ctxt s0 k lower head bs tx msg fence first _
D U P Seen CutHead Meter Place (proj1 Joint) RootFields)as Base.
pose proof(beacon_seed_buffer start head Meter BufHead (proj1(proj1 Base)))as SeedB.
assert(PathAt:forall cut,lower<=cut ->
packet_writer_steps start head cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
forall pre,Qzf46.driver_prefix head pre ->enters_loop frame_guard pre=true ->cut<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre /\banked_buffer_head start pre).
{ intros cut Le WriterSteps.
assert(Uc:unpaired_releases_from Qz1e.entry_call start cut)
by(intros p u f args q ls sh Full R0 Here E0 T A;exact(U p u f args q ls sh Full R0 Here E0 ltac:(lia) A)).
assert(Pc:saved_pair_words Qz1e.entry_call start cut)
by(intros tag u sp fp R0 T;exact(P tag u sp fp R0 ltac:(lia))).
pose proof(residual_packet_steps input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D B80 AfterLog Seen WriterSteps)as ShortSteps.
pose proof(short_packet_steps input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D Uc Pc B80 AfterLog Seen ShortSteps)as CopySteps.
pose proof(copy_packet_steps input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D Uc Pc Sponge B80 AfterLog Seen CopySteps)as OutSteps.
pose proof(output_packet_steps input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D Uc Pc B80 AfterLog Seen OutSteps)as MemSteps.
pose proof(mload_packet_steps input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D Uc Pc B80 AfterLog Seen MemSteps)as Steps.
pose proof(lookup_packet_steps input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D B80 AfterLog KeyGap Seen (fun a z j H On Run Next Cut Bh Bx W Rest=>
proj1(Steps a z j H On Run Next Cut Bh Bx W Rest)))as Div.
pose proof(separated_prefixes input ctxt s0 k cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D Uc Pc B80 AfterLog head Seen Base Packets SeedB
(fun a z j H On Run Next Cut Bh Bx W Short=>
proj2(Steps a z j H On Run Next Cut Bh Bx W(short_is_lookup_residual _ _ _ Short))Short)
(load_packet_steps input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D B80 AfterLog Seen
(division_packet_steps input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D B80 AfterLog Seen Div))
)as PrefixesAt.
exact PrefixesAt. }

pose proof(coupled_prefixes start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) lower
PathAt (fun cut _ RR=>beacon_read_prefix head cut bs pl rows n bo arr tx log buf msg fence first packet address
Mh Placed (proj1 Orders) BufHead Packets ReadSeed
(remaining_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first input ctxt s0 k head cut D Seen RR)))as CoupledAt.
pose proof(memory_steps_sound start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
lower input ctxt s0 k sys D eq_refl Sponge Mstart (Qz450.declaration_base guestAst _ s0 D) Seen U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) ltac:(rewrite Run;exact Time))as Memory.
pose proof(beacon_cache_base input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child
bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group)as CacheBase.
pose (Coupled:=fun Steps0=>CoupledAt(Memory
(beacon_steps_sound start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) lower input ctxt s0 k sys
D eq_refl Mstart (Qz450.declaration_base guestAst _ s0 D) Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) ltac:(rewrite Run;exact Time) U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps0))).
pose (Funded:=funded_steps start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) lower).
assert(FundedPast:Funded ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) lower /\past_meter head lower).
{ intro Steps.
destruct(Coupled (or_intror Steps))as(Pack & Reads).
assert(Past:earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) lower).
{ intros pre Prefix On High.
destruct(PathAt lower (N.le_refl _) Pack pre Prefix On ltac:(lia))as(Sep & Bank).
exact(conj Sep(conj Bank(read_iteration start pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(ReadHead Reads pre Prefix On ltac:(lia)) Bank))). }
split;[exact Past|].
exact(funded_meter_from_earlier start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) lower input ctxt s0 k sys
D eq_refl Mstart (Qz450.declaration_base guestAst _ s0 D) Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) ltac:(rewrite Run;exact Time) U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps lower (N.le_refl _) Past). }
pose (Snapshot:=dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).
pose (LocalDispatch:=fun x y:state 64 HostMemory.HostMemory=>
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y).
assert(FullLocal:forall x y,reached driver head frame_dispatch_call x ->
evaluate(frame_dispatch_call,x)=(None,y) ->Funded ->LocalDispatch x y).
{ intros x y Hit RunD Steps.
destruct(FundedPast Steps)as(Past & Credit).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(system_dispatch_successor start sys head x y endrun ret (proj1 Mstart) Root
SelfPath Drive Hit RunD)as(z & Trace & On & Eq & ClockY).
pose proof(successor_above_cut head z lower ltac:(rewrite Drive;exact TimeH) Trace On)as Strict.
pose proof(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock z) y (eq_sym Eq)
(proj2(proj2(Past z Trace On Strict))))as JointY.
split;[|exact JointY].
destruct(funded_dispatch_origin start sys head x lower Mstart Root SelfPath Hit ltac:(rewrite Run;exact Time))
as(pre & Prefix & OnPre & Before & FramePre).
exists lower,pre;exact(conj (N.le_refl _)(conj Prefix(conj OnPre(conj Before(conj FramePre(conj Past Credit)))))). }
assert(FullDispatch:(forall x y (op:word 8),reached driver head frame_dispatch_call x ->
eval x frame_opcode_fetch=Some(ValWord(w2w op)) ->~priced_stack_at x op ->evaluate(frame_dispatch_call,x)=(None,y) ->
lower<=clock y ->Inv x ->driver_stack_placed x ->driver_orders bs pl bo msg tx head x ->Live x ->LocalDispatch x y ->Snapshot x ->
Inv y /\driver_orders bs pl bo msg tx head y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx LocalAt SnapshotAt.
destruct(classic((w2n op=71 \/ w2n op=49 \/ w2n op=63 \/ w2n op=59 \/ w2n op=60)))as[Kind|NotSelf].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) AtHead)as(JointX & Copy & Safe).
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
unfold has_word in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct Kind as[Code|Kind].
- rewrite Code in Fetch.
destruct(beacon_readable_self_catalog input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96)
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root SelfPath Hit
ltac:(rewrite Run;exact Time) AtHead JointX SP Nib PL B80 AfterLog ltac:(lia) BA ltac:(lia) Fetch RunD (conj Ix Ox) Lx (proj1 SnapshotAt))
as(Post & Sy & Ly).
exact Post.
- destruct(local_beacon_balance_dispatch input ctxt s0 k (w2n op) lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96)
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root SelfPath Hit
ltac:(rewrite Run;exact Time) AtHead JointX SP Nib PL B80 AfterLog ltac:(lia) BA ltac:(lia) KeyGap Kind Fetch RunD (conj Ix Ox) Lx)
as(Post & Sy & Ly).
exact Post. }
destruct(classic(w2n op=84))as[Code|NotStorage].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) AtHead)as(JointX & Copy & Safe).
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
unfold has_word in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX & _ & kb & Kpl & StableX & LayoutX).
destruct(sload_storage_closed input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root SelfPath Hit
ltac:(rewrite Run;exact Time) AtHead JointX SP Nib PL B80 AfterLog ltac:(lia) BA ltac:(lia) KeyGap Kpl Fetch RunD (conj Ix Ox) StableX ReadX LayoutX)
as(Post & Sy & Ly & _).
exact Post. }
destruct(classic(w2n op=85))as[Code|NotWrite].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) AtHead)as(JointX & Copy & Safe).
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
unfold has_word in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX & _ & kb & Kpl & StableX & LayoutX).
destruct(sstore_storage_closed input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root SelfPath Hit
ltac:(rewrite Run;exact Time) AtHead JointX SP Nib PL B80 AfterLog ltac:(lia) BA ltac:(lia) KeyGap Kpl Fetch RunD (conj Ix Ox) StableX Addr ltac:(lia) Len ReadX LayoutX)
as(Post & Sy & Ly & _).
exact Post. }
destruct(classic(w2n op=255))as[Code|Not255].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) AtHead)as(JointX & Copy & Safe).
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
unfold has_word in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX & LogsX & kb & Kpl & StableX & LayoutX).
exact(destruct_catalog_closed cell dir floor packet stop input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root SelfPath Hit
ltac:(rewrite Run;exact Time) AtHead Sponge Fetch RunD AfterLog B80 JointX (proj1 Ox) ReadX LogsX LayoutX
eq_refl PL LogEnd BA ltac:(lia) SP Nib (proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=240 \/w2n op=245)))as[Code|NotCreateLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) AtHead)as(JointX & Copy & Safe).
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
pose proof(proj2(beacon_payload_input_floor input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local))as InputFloor.
unfold has_word in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX & LogsX & kb & Kpl & StableX & LayoutX).
refine(creation_catalog_dispatch cell dir floor packet stop (w2n op) input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root SelfPath Hit
ltac:(rewrite Run;exact Time) AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX (proj1 Ox) ReadX LayoutX LogsX
SP PL ltac:(lia) ltac:(lia) BA (proj2 Fences) Nib (conj Ix Ox) _).
pose proof(proj1 Ix)as(hpX & _ & _ & _ & _ & _ & LimX & BtX & TfX & FmX & MfX & FhX & _).
assert(DispatchOrder:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
pose proof(reached_trans _ _ _ _ _ _ SelfPath Hit)as PathX.
refine(creation_catalog_warm head cell dir floor packet stop (w2n op) input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart U P Root PathX ltac:(rewrite Run;exact Time) Sponge DispatchOrder B80 AfterLog LayoutX KeyGap
eq_refl PL LogEnd BA ltac:(lia) Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root SelfPath) SP (proj2 Fences) _).
refine(creation_open_catalog head cell dir floor packet stop (w2n op) input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart U P Root PathX ltac:(rewrite Run;exact Time) Sponge DispatchOrder B80 AfterLog LayoutX KeyGap
eq_refl PL LogEnd BA ltac:(lia) Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root SelfPath) SP (proj2 Fences) _).
exact(creation_launch_catalog head cell dir floor packet stop input ctxt s0 k sys x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D U P Root PathX ltac:(rewrite Run;exact Time) Sponge SP B80 AfterLog LayoutX LogsX Sx
eq_refl PL LogEnd BA ltac:(lia) Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root SelfPath) (ex_intro _ _ SelfPath) InputFloor (proj1 Fences) (proj2 Fences)). }
destruct(classic((w2n op=241 \/w2n op=242)))as[Code|NotPaidLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) AtHead)as(JointX & Copy & Safe).
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
pose proof(proj2(beacon_payload_input_floor input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local))as InputFloor.
unfold has_word in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX & LogsX & kb & Kpl & StableX & LayoutX).
exact(paid_catalog_closed cell dir floor packet stop (w2n op) input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root SelfPath Hit
ltac:(rewrite Run;exact Time) AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX (proj1 Ox) ReadX LayoutX LogsX
SP eq_refl PL LogEnd BA ltac:(lia) Nib InputFloor (proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=244 \/w2n op=250)))as[Code|NotQuietLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) AtHead)as(JointX & Copy & Safe).
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
pose proof(proj2(beacon_payload_input_floor input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local))as InputFloor.
unfold has_word in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX & LogsX & kb & Kpl & StableX & LayoutX).
pose proof(proj2 LocalAt)as JointY.
destruct JointY as(_ & (evY & rY & aaY & akY & _ & _ & _ & _ & LY) & _).
destruct(proj1 LY)as(stopB & _ & _ & _ & HpB & AlB & LimB & _).
exact(quiet_catalog_closed cell dir floor packet stop (w2n op) input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root SelfPath Hit
ltac:(rewrite Run;exact Time) AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX (proj1 Ox) ReadX LayoutX
SP (ex_intro _ stopB(conj HpB(conj AlB LimB))) PL InputFloor ltac:(lia) ltac:(lia) BA (proj2 Fences) Nib (conj Ix Ox)). }
destruct(classic(160<=w2n op<=164 /\
beacon_log_ready x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)))as[(Range & LogReady)|NotLog].
{ pose proof(proj1 LocalAt)as AtHead.
destruct(local_beacon_log_live start sys head x y lower (w2n op) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address (w2n packet+96)
Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) Hit
ltac:(rewrite Run;exact Time) AtHead Range Fetch RunD AfterLog (proj1 Fences)(proj2 Fences) Ix Sx Ox Lx LogReady)
as(Post & Sy & Ly).
exact Post. }
destruct(N.eq_dec (w2n op) 64)as[Hash|NotHash].
{ unfold w2w in Fetch;rewrite Hash in Fetch.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(beacon_ancestor_live start head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address (w2n packet+96)
(path_mapped _ _ _ _ Mh Hit) PL B80 AfterLog LogEnd BA ltac:(lia) Mstart
(reached_trans _ _ _ _ _ _ Seen Hit) Fetch RunD Ix Sx Ox Lx)as(Post & Sy & Ly).
exact Post. }
destruct(N.eq_dec (w2n op) 93)as[Code|Other].
2:{ destruct(classic((read_arithmetic op \/w2n op=92) \/ read_memory_code x(w2n op)))as[Kind|Rest].
2:{ assert(Case:read_case(w2n op))by exact(pending_read_byte x op ltac:(tauto) NotHash ltac:(tauto) No).
exfalso.
pose proof(proj1 LocalAt)as AtHead.
destruct(layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) AtHead)as(JointX & Copy & Safe).
assert(NoMem:~read_memory_code x(w2n op))by(intro Rmem;exact(Rest(or_intror Rmem))).
assert(NoLog:~(160<=w2n op<=164)).
{ intro Range;apply NotLog;refine(conj Range _).
exact(active_packet_log x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
(proj1(proj1(proj2 SnapshotAt)))). }
apply NotCreateLaunch.
exact(after_storage_cases _ (balance_byte_cases _ (funded_dispatch_byte x _ Other (memory_partition x _ NoMem Case) Safe) (fun Kind=>NotSelf(or_intror Kind))) NoLog (fun Self=>NotSelf(or_introl Self)) (fun LoadOp=>NotStorage LoadOp) (fun StoreOp=>NotWrite StoreOp) (fun SD=>Not255 SD) (fun Qop=>NotQuietLaunch Qop) (fun Pop=>NotPaidLaunch Pop)). }
pose proof(beacon_payload_digits input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local)as Digits.
destruct(beacon_payload_key input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local)as(Payload & KeyFloor).
pose proof(reached_trans _ _ _ _ _ _ At
(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))as PathX.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
assert(Interval:driver_stack_placed y /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\
FLOOKUP(globals y)(builder_index_name true)=FLOOKUP(globals x)(builder_index_name true) /\
(forall key,List.In key Qz1682.rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\
forall top a,heap_ptr_at x top ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl /\w2n sponge_frontier<=w2n a /\driver_workspace_order head a)) ->w2n a+8<=w2n top ->sk_safe bs log a ->memory y a=memory x a).
{ pose proof(proj1 Ix)as(top & _ & _ & _ & Ptr & _ & Max & _).
destruct Kind as[Ar|MemoryCode].
- destruct(beacon_read_interval input ctxt s0 k sys x y op bs pl tx msg fence first _ log
D Mstart Root PathX Ar Fetch RunD Digits KeyFloor PL KeyGap (proj1 Ix) Sx)as(Sy & Keys & Index & Counters & Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct L as[L|(Gap & Frontier & Work)];[exact(Mem a L (N.le_trans _ _ _ Z Max) Safe)|].
destruct(proj1(system_workspace_order input ctxt s0 k sys driver head a D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))Work)as(Da & Ka).
destruct(beacon_read_interval input ctxt s0 k sys x y op bs a tx msg fence first _ log
D Mstart Root PathX Ar Fetch RunD Da Ka ltac:(lia) KeyGap (proj1 Ix) Sx)as(_ & _ & _ & _ & MemA).
exact(MemA a (N.le_refl _) (N.le_trans _ _ _ Z Max) Safe).
- destruct(layout_memory_interval input ctxt s0 k sys head x y lower (w2n op) top bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
D Mstart U P Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) Hit
ltac:(rewrite Run;exact Time) (proj1 LocalAt) Ptr Max Sx MemoryCode Fetch RunD)as(Sy & Keys & Index & Counters & Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct L as[L|(_ & L & _)];apply Mem;lia. }
destruct Interval as(Sy & Keys & Index & Counters & Mem).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(evaluate_invariants _ _ _ _ RunD)as(Dom & _ & Byte & _).
destruct(beacon_interval_live head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address (w2n packet+96)
(path_mapped _ _ _ _ Msys PathX) PL B80 AfterLog LogEnd BA ltac:(lia)
Keys Index Counters Dom Byte Mem Ix Ox Lx)as(Post & Ly).
exact Post. }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(tstore_dispatch_live input ctxt s0 k sys x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first lower first (n2w 0) address (w2n packet+96)
D Mstart (Qz450.declaration_base guestAst _ s0 D) Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))
Cut U P AfterLog Sx (proj2(proj1 Ox)) (proj1(proj1 Ox)) Lx Fetch RunD)as(Ly & PairD & Saved & Sy & Fy & Wy).
assert(Iy:Inv y).
{ pose proof Pair as(_ & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
exact(PairD buf cell dir floor packet stop eq_refl ltac:(lia) ltac:(lia) Ix). }
destruct(beacon_payload_key input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local)as(Payload & KeyFloor).
pose proof(tstore_driver_inputs input ctxt s0 k driver sys head x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first cell
D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) KeyFloor Pair Journal (proj2 Ox) Saved)as Ky.
exact(conj Iy(conj(conj Wy Fy)Ky)). }
assert(PrefixReady:forall edge,lower<=edge ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) edge ->
past_meter head edge ->
(forall z, Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->edge<clock z ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\ Snapshot z /\
sload_head_cache start (state_frame z) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) /\
(edge=lower ->((forall x,reached driver head frame_dispatch_call x ->Snapshot x) /\ (forall z, Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\Live z)) /\
(forall x y,reached driver head frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->driver_stack_placed y /\Live y))).
{ intros edge LeEdge Past Credit.
destruct(beacon_root_target input ctxt s0 k beacon sys fin rv lower bs head msg
D Beacon First EntryFrame SysBs U P Run Time
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) SlotHead)
as(dst & ToDst & DstEnd & MsgFit).
assert(L0:Live head).
{ destruct(Packets child)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
pose proof(beacon_payload_digits input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
pose proof Local as Lpl;unfold has_word in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
refine(beacon_storage_joint_ready input ctxt s0 k lower edge beacon sys fin rv after launch launched head endrun ret child
bs pl rows n bo arr tx log buf msg fence first packet stop address cell dir floor dst Snapshot
D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia)
(proj2 Fences) L0 ToDst DstEnd MsgFit LeEdge Past Credit SP Nib Digits ltac:(lia) BA ltac:(lia) Addr ltac:(lia) Len KeyGap
(conj Joint(conj Orders(fun _ _=>eq_refl))) _).
intros kb Kpl Stable C A SeedC.
assert(Recovered:forall a b,edge<=clock b ->
layout_past head (fun x=>C x /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x) a b ->
C a ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->
storage_key_order bs tx /\readable_launcher bs tx msg fence first a /\
log_packet_head a bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a /\(edge<clock b ->suspended_clear a msg)).
{ intros a b Later History Ca Ga.
pose proof Ca as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & _ & _ & (hpL & _ & _ & _ & _ & _ & Limit & Bt & Tf & Fm & Mf & Fh & BsL & TsL & _) & _) & _).
assert(DispatchOrder:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
destruct(dispatch_history bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) head a b C
(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)
(fun x y Frame Cx Gx=>conj
(storage_layout_frame start x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb B80 AfterLog Frame Cx)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Frame Gx))
Ca Ga
(beacon_log_packet_head head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Placed RootFields L0)
History)as[(pre & PathPre & OnPre & FramePre & LtPre & All)|(traceCut & TraceBound & PriorStates & PriorLogs & Loss)].
{ pose proof(dispatch_readable bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys head lower edge (clock pre) kb
(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)
dst D U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) ltac:(rewrite Run;exact Time)
Sponge KeyGap Seen LeEdge ltac:(lia) Credit B80 AfterLog Past (fun z Pz Lz=>proj1(All z Pz Lz)) (fun z Pz Lz=>proj2(All z Pz Lz)) (fun x Gx=>proj2(proj1(proj2 Gx)))
(fun x Gx=>proj1(proj1(proj2 Gx)))
(proj1 Fences) (proj2 Fences)
ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];
split;[lia|split;[exact BA|split;[lia|exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z (dec_clock z) eq_refl Gz)]]])
ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split;
[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z (dec_clock z) eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])
SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks
(match Meter with ex_intro _ depth Hdepth => creation_seed head depth (proj1 Hdepth) end)
(match Meter with ex_intro _ depth Hdepth =>
seed_saved_callers bs tx msg fence first head depth (proj1 Hdepth) end) DispatchOrder)as ReadAll.
pose proof(ReadAll pre PathPre OnPre (N.le_refl _))as ReadPre.
pose proof(readable_same bs tx msg fence first (dec_clock pre) a FramePre ReadPre)as ReadA.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre a FramePre
(proj2(All pre PathPre (N.le_refl _))))as GoodA.
destruct(Past pre PathPre OnPre ltac:(lia))as(_ & _ & JointPre).
pose proof(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) a FramePre JointPre)as JointA.
refine(conj DispatchOrder(conj ReadA(conj GoodA(conj JointA _)))).
intro StrictAfter.
refine(suspended_same pre a msg FramePre _).
refine(suspended_before_finish start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb (clock pre-1) input ctxt s0 k sys lower
Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P ltac:(rewrite Run;exact Time) KeyGap
D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia) BA ltac:(lia) DispatchOrder Len ltac:(lia)
(match Meter with ex_intro _ depth Hdepth => ex_intro _ depth (proj1 Hdepth) end) _ (proj1 Fences) (proj2 Fences) Fit B80 AfterLog LogLow Addr pre PathPre OnPre ltac:(lia)).
{ intros z Pz Onz Tz;destruct(All z Pz ltac:(lia))as((Cz & Gz) & GoodZ).
refine(conj Cz(conj Gz(conj GoodZ (conj (Past z Pz Onz ltac:(lia)) (conj (readable_same bs tx msg fence first (dec_clock z) z eq_refl (ReadAll z Pz Onz ltac:(lia))) _))))).
pose proof(Qz189a.buffer_prefix_reached head z Pz)as LoopZ.
split;[|exact(conj (Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qz5f7.consumer_arenas start z frame_loop lower Mstart (Qz450.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Seen LoopZ) ltac:(lia)). }
}
exfalso.
assert(EarlierBound:edge<traceCut)by lia.
assert(Filtered:log_remaining bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
head traceCut C (log_account_filter bs pl tx msg head)).
2:{ destruct(loss_between bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys head lower edge traceCut traceCut kb
(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)
(log_account_filter bs pl tx msg head) dst D U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) ltac:(rewrite Run;exact Time)
Sponge KeyGap Seen LeEdge EarlierBound (N.le_refl _) Credit B80 AfterLog Past PriorStates PriorLogs (fun x Gx=>proj2(proj1(proj2 Gx)))
(fun x Gx=>proj1(proj1(proj2 Gx)))
(proj1 Fences) (proj2 Fences)
ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];
split;[lia|split;[exact BA|split;[lia|exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z (dec_clock z) eq_refl Gz)]]])
ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split;
[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z (dec_clock z) eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])
SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks
(match Meter with ex_intro _ depth Hdepth => creation_seed head depth (proj1 Hdepth) end)
(match Meter with ex_intro _ depth Hdepth =>
seed_saved_callers bs tx msg fence first head depth (proj1 Hdepth) end) DispatchOrder Filtered)as(ReadAll & Between).
refine(route_finish_loss start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb (clock b) traceCut input ctxt s0 k sys lower
Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P ltac:(rewrite Run;exact Time) KeyGap
D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia) BA ltac:(lia) DispatchOrder Len ltac:(lia) (N.lt_le_incl _ _ TraceBound)
(match Meter with ex_intro _ depth Hdepth => ex_intro _ depth (proj1 Hdepth) end) _ (proj1 Fences) (proj2 Fences) Fit B80 AfterLog LogLow Addr _).
{ intros z Pz Onz Tz;destruct(PriorStates z Pz ltac:(lia))as(Cz & Gz).
refine(conj Cz(conj Gz(conj (PriorLogs z Pz Tz) (conj (Past z Pz Onz ltac:(lia)) (conj (ReadAll z Pz Onz Tz) _))))).
pose proof(Qz189a.buffer_prefix_reached head z Pz)as LoopZ.
split;[|exact(conj (Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qz5f7.consumer_arenas start z frame_loop lower Mstart (Qz450.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Seen LoopZ) ltac:(lia)). }
refine(finish_loss_at start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut Mh Fit B80 AfterLog LogLow Addr _).
refine(cleanup_is_child bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start head traceCut edge C _ Mh EarlierBound Past _).
apply final_packet_writer;exact Between. }
refine(log_loss_accounts bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys head lower edge traceCut kb cell dir floor packet stop dst D U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) ltac:(rewrite Run;exact Time)
ltac:(lia) KeyGap B80 AfterLog LeEdge EarlierBound Past Credit Kpl PL Stable
SP Nib (proj2(beacon_payload_key input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local))
ltac:(lia) BA ltac:(lia) Addr ltac:(lia) Len ToDst DstEnd MsgFit (fun x Px E=>proj2(PriorStates x Px (N.lt_le_incl _ _ E))) _).
refine(log_loss_writers bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k head lower edge traceCut kb D U P Seen SP PL B80 AfterLog LeEdge EarlierBound Past Credit _).
refine(filter_memory_actions bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k head lower edge traceCut kb after_lookup_filter after_memory_filter
D U P Seen B80 AfterLog LeEdge EarlierBound Past (basic_memory_actions input ctxt s0 k D) _).
refine(log_loss_after_lookup bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k head edge traceCut kb D Seen Stable KeyGap B80 AfterLog EarlierBound
(fun x Pr On Lt=>proj1(Past x Pr On Lt)) _).
refine(log_loss_after_arith bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k head edge traceCut kb D Seen Digits PL Mh B80 AfterLog EarlierBound
(fun x Pr On Lt=>proj1(Past x Pr On Lt)) _).
exact Loss. }
split.
{ intros a b q SiteA Later History Ca Ga.
destruct(Recovered a b Later History Ca Ga)as(_ & ReadA & GoodA & _).
exact(conj ReadA(conj GoodA(ex_intro _ kb(conj Kpl(conj (Stable _ _ SiteA) Ca))))). }
split;[|split].
3:{ intros a b op LogDispatchSite Fetch LogDispatchBody LogDispatchBound Orig Test Pending LogDispatchSelf Missing History Ca Ga.
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96) LeEdge (N.lt_le_incl _ _ LogDispatchBound) Orig Past Credit)as AtHead.
destruct(Recovered a b (N.lt_le_incl _ _ LogDispatchBound) History Ca Ga)as(DispatchOrder & ReadA & GoodA & JointA & _).
destruct(classic(w2n op=255))as[SelfDestruct|OtherOpcode].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfDestruct in Fetch.
exact(destruct_storage_closed input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite
ltac:(rewrite Run;exact Time) AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA GoodA Ca). }
destruct(classic(w2n op=71))as[SelfBalance|NotSelf].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfBalance in Fetch.
exact(self_storage_closed input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite
ltac:(rewrite Run;exact Time) AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca). }
destruct(classic(w2n op=84))as[Code84|Not84].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code84 in Fetch.
exact(proj2(proj2(proj2(sload_storage_closed input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite
ltac:(rewrite Run;exact Time) AtHead JointA SP Nib PL B80 AfterLog ltac:(lia) BA ltac:(lia)
KeyGap Kpl Fetch LogDispatchBody Ga (Stable _ _ LogDispatchSite) ReadA Ca)))). }
destruct(classic(w2n op=85))as[Code85|Not85].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code85 in Fetch.
exact(proj2(proj2(proj2(sstore_storage_closed input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite
ltac:(rewrite Run;exact Time) AtHead JointA SP Nib PL B80 AfterLog ltac:(lia) BA ltac:(lia)
KeyGap Kpl Fetch LogDispatchBody Ga (Stable _ _ LogDispatchSite) Addr ltac:(lia) Len ReadA Ca)))). }
intros ActiveA Gb Not93 _ _.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB & _ & _ & _ & HpB & AlB & LimB & _).
exact(quiet_storage_closed (w2n op) input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite
ltac:(rewrite Run;exact Time) AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca SP (ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(paid_storage_closed (w2n op) input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite
ltac:(rewrite Run;exact Time) AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(creation_storage_dispatch (w2n op) input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite
ltac:(rewrite Run;exact Time) AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca GoodA SP _).
refine(creation_storage_warm (w2n op) input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart U P Root (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite)
ltac:(rewrite Run;exact Time) Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(creation_open_guard (w2n op) input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart U P Root (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite)
ltac:(rewrite Run;exact Time) Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(creation_launch_storage input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D U P Root (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) LogDispatchSite)
ltac:(rewrite Run;exact Time) Sponge SP B80 AfterLog Ca GoodA (proj1 ActiveA)). }
assert(NoLog:~(160<=w2n op<=164)).
{
intro Range;destruct(Missing Range)as[Heap Bad].
pose proof(log_layout_obstruction start a bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Ca Heap Bad)as Obs.
exact(active_packet_clear a bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
(proj1 GoodA)(proj1(proj2 GoodA)) Obs). }
pose proof(proj2 Pending)as Bytes.
clear - Bytes Not84 Not85 Not93 NotSelf OtherOpcode NoLog NotQuiet NotPaid.
change (List.In (w2n op) (71::84::85::93::160::161::162::163::164::240::241::242::244::245::250::255::nil)%list) in Bytes.
cbn[List.In]in Bytes;repeat destruct Bytes as[CodeByte|Bytes];try contradiction;lia. }
- intros x y Ax Done R T Orig FOrigin Other Go History Cx (Ix & Ox) (Sx & Lx).
destruct(Recovered x y (N.lt_le_incl _ _ T) History Cx (conj Ix Ox))as(KeyOrderX & ReadX & LogsX & _ & ClearX).
pose proof FOrigin as(pre & Pr & On & FrameFin & CutFin & BeforeFin).
pose proof(Past pre Pr On ltac:(lia))as Earlier.
pose proof(finish_creation_storage input ctxt s0 k lower sys head pre x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb
D Mstart Root (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) Ax)
U P ltac:(rewrite Run;exact Time) PL B80 AfterLog ltac:(lia) BA ltac:(lia) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) KeyOrderX
(proj1 Fences) (proj2 Fences) Fit LogLow Addr FrameFin BeforeFin (conj Ix Ox) Lx Cx Earlier ReadX (ClearX T) LogsX y)as Create.
assert(RetSites:returning_sites head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y).
{ destruct(read_observation bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x start
(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x FrameFin
(conj (proj1(proj2(proj2 Earlier))) (proj1(proj2(proj2(proj2 Earlier))))))
(selected_buffer start pre x FrameFin BeforeFin (proj1(proj2 Earlier))))as(J & Links).
exact(creation_sites_sound head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ReadX
(joint_to_reads x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first J) Links
(creation_sites_of_storage head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb x y Create)). }
destruct Orig as(z0 & z & Pz0 & Oz0 & IterZ & Oz & _ & ZFrame & ZTime & _).
pose proof(Qzf46.prefix_next head z0 z Pz0 Oz0 IterZ)as Pz.
destruct(Past z Pz Oz ltac:(lia))as(SepZ & BankZ & _).
pose proof(selected_buffer start pre x FrameFin BeforeFin (proj1(proj2 Earlier)))as SelX.
destruct(beacon_finish_select head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y
(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr (proj1 Fences)(proj2 Fences)(conj Ix Ox) Done R
(separated_sites_sound head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y
FrameFin SelX Sx (proj1(proj1 Ox)) Lx (proj1 Earlier)
(returning_sites_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y z
Pz Oz ZFrame ZTime SepZ BankZ RetSites)))as((Gy & _) & [Stop|Ay]).
{ contradiction. }
split;[|exact Gy].
exact(storage_finish start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y
(path_mapped _ _ _ _ Mh Ax)(conj Ix Ox)Lx Fit B80 AfterLog LogLow Addr Done R Go (proj1 Fences)(proj2 Fences)
(ex_intro _ pre(conj FrameFin(conj BeforeFin Earlier)))
(proj1 Ay) Cx
(storage_saved_parent start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ReadX (ClearX T)
Create)).
- intros x y op Hit Fetch RunD TimeD Origin No SnapshotX Cx (Ix & Ox) (Sx & Lx).
assert(LocalXY:LocalDispatch x y).
{ split.
- exact(dispatch_layout_at start head x y lower edge bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96) LeEdge ltac:(lia) Origin Past Credit).
- destruct Origin as(pre & next & Pr & On & Iter & OnNext & _ & FrameY & ClockY & _).
exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock next) y FrameY
(proj2(proj2(Past next (Qzf46.prefix_next head pre next Pr On Iter) OnNext ltac:(lia))))). }
exact(FullDispatch x y op Hit Fetch No RunD ltac:(lia) Ix Sx Ox Lx LocalXY SnapshotX). }
(* PrefixReady only uses strictly earlier heads. It can therefore
      supply the snapshots required by the metering induction itself. *)
assert(ByCut:snapshot_steps start head bs pl rows n bo arr tx log buf msg fence first packet address
(fun z=>beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\ Snapshot z) lower).
{ intros edge LeEdge Past Credit;split.
2:{ intro Snap.
assert(OrderX:storage_key_order bs tx).
{ pose proof(proj1 Joint)as(hpX & _ & _ & _ & _ & _ & LimX & BtX & TfX & FmX & MfX & FhX & _).
split;[apply block_key_above_record|];lia. }
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
pose proof Local as Lpl;unfold has_word in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(beacon_payload_digits input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local)as Digits.
assert(L0:Live head).
{ destruct(Packets child)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
destruct(beacon_storage_layout_seed input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child
bs pl rows n bo arr tx log buf msg fence first packet stop address
D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia)
(proj2 Fences) L0)as(kb & Kpl & Stable & _).
pose proof(proj2(beacon_payload_input_floor input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local))as InputFloor.
(* Launches and cleanup preserve order above the cut. At the cut itself
            we need the packet, bank and read invariants together. *)
assert(BothSteps:activation_writes start head edge bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) after_destruct_reads /\
boundary_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first after_destruct_reads head edge).
{ refine(ordered_activation start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address edge
input ctxt s0 k sys lower D eq_refl Mstart Mh U P Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))
ltac:(rewrite Run;exact Time) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) PL B80 AfterLog LogEnd BA ltac:(lia) KeyGap Addr ltac:(lia) Len OrderX Fit LogLow (proj1 Fences) (proj2 Fences) LeEdge InputFloor Past Credit
(match Meter with ex_intro _ depth Hdepth => ex_intro _ depth (proj1 Hdepth) end) _).
intros z Pz Onz Tz;destruct(Snap z Pz Onz Tz)as(Gz & ReadZ & GoodZ & KeysZ).
refine(conj Gz(conj (Past z Pz Onz Tz)(conj ReadZ(conj _ (conj (Credit z Pz Onz Tz)(conj GoodZ KeysZ)))))).
exact(Qz5f7.consumer_arenas start z frame_loop lower Mstart (Qz450.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Seen (Qz189a.buffer_prefix_reached head z Pz)) ltac:(lia)). }
destruct BothSteps as(PacketStep & Reads).
pose proof(boundary_writes_destruct start head edge bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P
ltac:(rewrite Run;exact Time) SP Nib LogEnd BA ltac:(lia) KeyGap B80 AfterLog eq_refl (proj1 Fences) (proj2 Fences)
LeEdge Past Credit Snap PL PacketStep)as Post255.
assert(Packet84:boundary_writes start head edge bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) after_transient).
{ refine(boundary_writes_storage start head edge bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P
ltac:(rewrite Run;exact Time) SP Nib ltac:(lia) BA ltac:(lia) KeyGap B80 AfterLog Addr ltac:(lia) Len LeEdge Past Credit _ PL Post255).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx & Targets & Pack & KeysX).
refine(conj Gx(conj Targets(conj Pack(conj _ KeysX)))).
intro Tick.
refine(suspended_before_finish start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb (clock x-1) input ctxt s0 k sys lower
Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P ltac:(rewrite Run;exact Time) KeyGap
D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia) BA ltac:(lia) OrderX Len ltac:(lia)
(match Meter with ex_intro _ depth Hdepth => ex_intro _ depth (proj1 Hdepth) end) _ (proj1 Fences) (proj2 Fences) Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(Snap z Pz Onz ltac:(lia))as(Gz & ReadZ & GoodZ & kbZ & _ & KeyZ & Cz).
pose proof(Qz189a.buffer_prefix_reached head z Pz)as LoopZ.
rewrite (Stable _ _ LoopZ) in KeyZ;injection KeyZ as <-.
refine(conj Cz(conj Gz(conj GoodZ (conj (Past z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj (Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qz5f7.consumer_arenas start z frame_loop lower Mstart (Qz450.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Seen LoopZ) ltac:(lia)). }
clear kb Kpl Stable.
assert(PacketsAt:packet_at_cut start head edge bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).
{ pose proof(boundary_writes_transient start head edge bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower D eq_refl Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P
ltac:(rewrite Run;exact Time) Sponge B80 AfterLog LeEdge Past Credit
ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx & Targets & _ & KeysX);
exact(conj (proj2(proj1(proj2 Gx))) KeysX)) (proj1(proj2(proj2(proj1 Pair)))) Packet84)as PacketRest.
refine(boundary_writes_self start head edge bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower D eq_refl Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P
ltac:(rewrite Run;exact Time) Sponge B80 AfterLog LeEdge Past Credit _ PacketRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx & Targets & _ & kb & _ & _ & Layout).
exact(conj (proj2(proj1(proj2 Gx))) (conj Targets(ex_intro _ kb Layout))). }
split;[exact PacketsAt|].
pose proof(packet_successor start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
lower input ctxt s0 k sys edge D eq_refl Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))
ltac:(rewrite Run;exact Time) U P AfterLog B80 KeyGap Sponge LeEdge Past Credit
(fun x Pr On Lt=>proj1(proj2(proj2(Snap x Pr On Lt)))) PacketsAt)as WritersAt.
pose proof(boundary_reads_destruct input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96) cell dir floor packet stop D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P
ltac:(rewrite Run;exact Time) B80 AfterLog SP Nib PL LogEnd BA ltac:(lia) eq_refl (proj1 Fences) (proj2 Fences)
(fun y Pr On T=>proj2(PathAt edge LeEdge WritersAt y Pr On T)) LeEdge Past Credit Snap Reads)as Read255.
pose proof(boundary_reads_store input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96) cell dir floor packet stop D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P
ltac:(rewrite Run;exact Time) B80 AfterLog SP Nib PL ltac:(lia) BA ltac:(lia) Addr ltac:(lia) Len KeyGap LeEdge Past Credit
ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx & Targets & _ & KeysX);
exact(conj Gx(conj Targets KeysX))) Read255)as Read85.
pose proof(boundary_reads_sload input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96) cell dir floor packet stop D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P
ltac:(rewrite Run;exact Time) B80 AfterLog SP Nib PL ltac:(lia) BA ltac:(lia) KeyGap LeEdge Past Credit
ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx & Targets & _ & KeysX);
exact(conj Gx(conj Targets KeysX))) Read85)as Read84.
pose proof(boundary_reads_transient input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96) D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P
ltac:(rewrite Run;exact Time) B80 AfterLog LeEdge Past Credit
ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx & Targets & _ & kb & _ & _ & Layout);
exact(conj (proj2(proj1(proj2 Gx))) (ex_intro _ kb Layout))) Read84)as ReadRest.
refine(boundary_reads_self input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96) D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P
ltac:(rewrite Run;exact Time) Sponge OrderX LeEdge Past Credit _ ReadRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx & Targets & _).
exact(conj (proj2(proj1(proj2 Gx))) Targets). }
intros z Pr On Lt.
destruct(proj1(PrefixReady edge LeEdge Past Credit)z Pr On Lt)as(Gz & Sn & _).
exact(conj Gz Sn). }
assert(Paid:Funded).
{
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
pose proof Local as Lpl;unfold has_word in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
assert(MsgLow:w2n msg+176<=scratchStart).
{ destruct(proj1 Joint)as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
pose proof(proj1 Joint)as(hpX & _ & _ & _ & _ & _ & LimX & BtX & TfX & FmX & MfX & FhX & _).
assert(DispatchOrder:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
pose proof(snapshot_funding start head bs pl rows n bo arr tx log buf msg fence first packet address
(fun z=>beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\
dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) z)
lower cell dir floor stop (fun z Data=>Data) ByCut)as PaidCut.
pose proof(paid_funding_sound start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
(fun z=>beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\
dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) z)
lower input ctxt s0 k sys D eq_refl Mstart Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P ltac:(rewrite Run;exact Time)
PL B80 AfterLog SP KeyGap DispatchOrder
ltac:(intros z (Gz & ReadZ & LogZ & keyZ & _ & _ & LayoutZ);
exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ))))) PaidCut)as LaunchSteps.
pose proof(launch_funding_sound start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
(fun z=>beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\
dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) z)
lower input ctxt s0 k sys D eq_refl Mstart Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P ltac:(rewrite Run;exact Time)
PL B80 AfterLog SP DispatchOrder
ltac:(intros z (Gz & ReadZ & LogZ & keyZ & _ & _ & LayoutZ);
exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ))))) LaunchSteps)as WriterSteps.
pose proof(writer_funding_sound start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
(fun z=>beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\
dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) z)
lower input ctxt s0 k sys D eq_refl Mstart Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P ltac:(rewrite Run;exact Time)
PL B80 AfterLog ltac:(lia) BA ltac:(lia) SP Nib DispatchOrder Fit LogLow Addr (proj1 Fences)(proj2 Fences)
(fun z Data=>conj(proj1 Data)(conj(proj1(proj2 Data))(proj1(proj2(proj2 Data))))) WriterSteps)as CleanupSteps.
pose proof(cleanup_funding_sound start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
(fun z=>beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\
dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) z)
lower Fit MsgLow B80 AfterLog LogLow Addr
(fun z Pr Data=>conj (path_mapped _ _ _ _ Mstart
(reached_trans _ _ _ _ _ _ Seen (Qz189a.buffer_prefix_reached head z Pr)))
(conj (proj1 Data)(proj1(proj2(proj2 Data))))) CleanupSteps)as StoreSteps.
refine(store_funding_sound start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
_ lower input ctxt s0 k sys D eq_refl Mstart Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) ltac:(rewrite Run;exact Time)
SP Nib PL B80 KeyGap AfterLog ltac:(lia) BA U P _ StoreSteps).
intros z (Gz & Readable & _ & Layout).
split;[exact(proj1(proj2 Readable))|split;[|exact Layout]].
exists cell,dir,floor,packet,stop;split;[exact Gz|lia]. }
assert(Resolve:(forall x y,reached driver head frame_finish_select x ->has_word x(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,x)=(None,y) ->lower<=clock y ->finish_origin head x y ->~simple_root_finish x ->Inv x ->driver_stack_placed x ->
driver_orders bs pl bo msg tx head x ->Live x ->(Funded ->returning_sites head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y) ->
beacon_finish_sites head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y)).
{ intros x y Ax Done R TimeY Origin Other Ix Sx Ox Lx SnapshotAt.
destruct(Coupled(or_intror Paid))as(Pack & _).
pose proof(PathAt lower (N.le_refl _) Pack)as Prefixes.
pose proof Origin as(pre & Prefix & On & Frame & Cl & CutX).
destruct(Prefixes pre Prefix On (N.le_trans _ _ _ TimeY Cl))as(Sep & Bank).
pose proof(selected_buffer start pre x Frame CutX Bank)as Selected.
exact(separated_sites_sound head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y
Frame Selected Sx (proj1(proj1 Ox)) Lx Sep
(returning_sites_sound head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y endrun ret lower
(proj1 Mh) Drive Ax Done R TimeH Prefixes (SnapshotAt Paid))). }
assert(Ready:Funded ->((forall x,reached driver head frame_dispatch_call x ->Snapshot x) /\ (forall z, Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\Live z)) /\
(forall x y,reached driver head frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->driver_stack_placed y /\Live y)).
{ intro Steps;destruct(FundedPast Steps)as(Past & Credit).
exact(proj2(PrefixReady lower (N.le_refl _) Past Credit)eq_refl). }
assert(Complete:forall x y (op:word 8),reached driver head frame_dispatch_call x ->
eval x frame_opcode_fetch=Some(ValWord(w2w op)) ->~priced_stack_at x op ->evaluate(frame_dispatch_call,x)=(None,y) ->
lower<=clock y ->Inv x ->driver_stack_placed x ->driver_orders bs pl bo msg tx head x ->Live x ->
(Inv y /\driver_orders bs pl bo msg tx head y) /\driver_stack_placed y /\(~rollback_priced_dispatch x ->Live y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx.
split;[exact(FullDispatch x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx (FullLocal x y Hit RunD Paid) (proj1(proj1(Ready Paid))x Hit))|].
destruct(proj2(Ready Paid)x y Hit RunD)as(Sy & Ly);exact(conj Sy(fun _=>Ly)). }
destruct(Restore (fun x y Ax Done R TimeY Origin Other Ix Sx Ox Lx=>
beacon_finish_select head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y
(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr (proj1 Fences)(proj2 Fences)(conj Ix Ox) Done R
(Resolve x y Ax Done R TimeY Origin Other Ix Sx Ox Lx (fun Steps=>returning_sites_of_prefix head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y (proj2(proj1(Ready Steps))))))
Complete)as(EndInv & Pub & (Order & Fields) & Early & Observed & Returned).
split;[exact Early|split].
{ intros h z r SeenH CallH.
assert(h=head)by exact(unique_system_driver sys h head (proj1 Msys) SeenH
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))).
subst h;rewrite Drive in CallH;injection CallH as _ <-;exact Observed. }
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBufPrep.
pose proof Prior as(_ & (iP & hP & kP & jP & hdP & tP & _ & _ & _ & _ & _ & _ & _ & BAP & _) & _).
pose proof(JournalBound log Journal)as EnvLogPrep.
pose proof(beacon_band_prepared input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv after msg tx log buf floor tab
D Beacon First EntryFrame U P Time Run Pair Cell At Msg Warm Journal Geo Sponge
ltac:(pose proof Prior as((_ & PLow & PL & _) & _);lia) KeyGap ltac:(lia)
(band_outer _ _ _ _ _ _ Empty InitBand) BandSnap)as PrepBand.
assert(Below:w2n buf<=scratchStart).
{ destruct Group as(h & os & fs & ws & _ & _ & Max & _ & TxEnd & Gap & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max;pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo);lia. }
assert(Tlaunch:lower<=clock launch)by(pose proof(reached_clock _ _ _ _ Head);pose proof(evaluate_clock _ _ _ _ Drive);lia).
destruct(FundedPast Paid)as(ScanPast & ScanCredit).
pose proof(proj1(PrefixReady lower (N.le_refl _) ScanPast ScanCredit))as ScanReady.
assert(BandReady:outer_seed head bs tab ->rows_at_base head bs(band_end buf) ->
band_frame head endrun bs tab log buf /\rows_at_base endrun bs(band_end buf)).
{ intros Em Snap.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBuf.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo)as BufTx.
pose proof Prior as(_ & (i0 & h0 & k0 & j0 & hd0 & t0 & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
pose proof(JournalBound log Journal)as EnvLog.
assert(BsLow:88<=w2n bs)by(pose proof Prior as((_ & PLow & PL & _) & _);lia).
pose proof(add_band_ownership head bs tx msg fence first _ buf HeadGroup Orders
ltac:(pose proof Em as(_ & _ & Bt & Tk);lia) ltac:(lia) ltac:(lia)
Snap)as Extra.
apply(band_driver head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab endrun ret lower
Mh Drive TimeH Fit BsLow ltac:(lia) ltac:(lia) ltac:(lia) AfterLog Addr Em Extra).
- intros x Pr On Lt;exact(proj2(proj1(Ready Paid))x Pr On).
- intros x y Pr On Step Again Lt Ix.
pose proof(evaluate_clock _ _ _ _ Step)as Txy;change(clock y<=clock x-1)in Txy.
destruct(ScanPast x Pr On ltac:(lia))as(_ & _ & JointX).
destruct JointX as(_ & (ev & rec & _ & _ & Fr & Bound & Gap & St & _) & _).
assert(Plx:driver_stack_placed x)by(exists ev,rec;exact(conj Fr(conj Bound(conj Gap St)))).
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(Qz189a.buffer_prefix_reached head x Pr)as Loop.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Seen Loop)
(while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(reached_child _ _ _ _ _ _ Loop (while_body_run _ _ _ w Enter Pos Cl))as InDriver.
pose proof(beacon_payload_digits input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local)as DigitsBand.
destruct(beacon_payload_key input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local)as(_ & KeyFloorBand).
pose proof Pair as((_ & _ & PLBand & _) & _).
assert(FundingBand:layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).
{ exists lower,x;split;[lia|split;[exact Pr|split;[exact On|split;[lia|exact(conj eq_refl(conj ScanPast ScanCredit))]]]]. }
destruct(ScanReady x Pr On ltac:(lia))as((_ & (WarmX & FieldsX) & _) & (ReadBandX & GoodLogX & kbX & LowX & KeyX & LayoutX) & _).
destruct(ScanPast x Pr On ltac:(lia))as(SepX & BankX & LiveX).
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & NibBand & SPBand & LocalPl & _).
unfold has_word in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1(ScanReady y (Qzf46.prefix_next _ _ _ Pr On Step) Again Lt))as PostBand.
destruct(proj1(proj1 PostBand))as(stopB & _ & _ & _ & HpB & AlB & LimB & _).
destruct(ScanPast y (Qzf46.prefix_next _ _ _ Pr On Step) Again Lt)as(_ & _ & JointY).
destruct JointY as(_ & (evY & recY & _ & _ & FrY & BoundY & GapY & StY & _) & _).
assert(Ply:driver_stack_placed y)by(exists evY,recY;exact(conj FrY(conj BoundY(conj GapY StY)))).
destruct(proj2(proj1(Ready Paid))x Pr On)as(GxBand & LiveBand).
assert(OrderBand:storage_key_order bs tx)by(pose proof(proj1(proj1 GxBand))as(hpX & _ & _ & _ & _ & _ & MaxBand & LimX & BtX & TfX & FmX & MfX & FhX & _);split;[apply block_key_above_record|];lia).
assert(SafeBand:suspended_clear x msg).
{ assert(L0:Live head).
{ destruct(Packets child)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
destruct(beacon_storage_layout_seed input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child
bs pl rows n bo arr tx log buf msg fence first packet stop address
D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PLBand B80 AfterLog ltac:(lia)
(proj2 Fences) L0)as(kb0 & Kpl & Stable & _).
rewrite (Stable _ _ Loop) in KeyX;injection KeyX as <-.
refine(suspended_before_finish start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb0 (clock x-1) input ctxt s0 k sys lower
Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) U P ltac:(rewrite Run;exact Time) KeyGap
D eq_refl Seen Mh Mstart DigitsBand PLBand SPBand Kpl NibBand ltac:(lia) BA ltac:(lia) OrderBand Len ltac:(lia)
(match Meter with ex_intro _ depth Hdepth => ex_intro _ depth (proj1 Hdepth) end) _ (proj1 Fences) (proj2 Fences) Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(ScanReady z Pz Onz ltac:(lia))as(Gz & (ReadZ & GoodZ & kbZ & _ & KeyZ & Cz) & _).
pose proof(Qz189a.buffer_prefix_reached head z Pz)as LoopZ.
rewrite (Stable _ _ LoopZ) in KeyZ;injection KeyZ as <-.
refine(conj Cz(conj Gz(conj GoodZ (conj (ScanPast z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj (ScanCredit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qz5f7.consumer_arenas start z frame_loop lower Mstart (Qz450.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Seen LoopZ) ltac:(lia)). }
pose proof(finish_band_at_iteration input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab
D Mstart Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))
U P ltac:(rewrite Run;exact Time) PLBand B80 AfterLog ltac:(lia) BA ltac:(lia) SPBand NibBand (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) OrderBand
(proj1 Fences) (proj2 Fences) Fit LogLow Addr GxBand LiveBand LayoutX (ScanPast x Pr On ltac:(lia)) ReadBandX SafeBand GoodLogX
Em ltac:(lia) ltac:(lia) (band_deposit_complete input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab
D Mstart (Qz450.declaration_base guestAst _ s0 D) Root U P ltac:(rewrite Run;exact Time)
PLBand B80 AfterLog ltac:(lia) BA ltac:(lia) SPBand NibBand (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) OrderBand Em BsLow KeyGap ltac:(lia) ltac:(lia) Fit Addr))as FinishBand.
pose proof(band_cleanup_body head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y
(path_mapped _ _ _ _ Mh Loop) GxBand LiveBand Ply Fit BsLow ltac:(lia) KeyGap ltac:(lia) ltac:(lia) AfterLog Addr Em
(band_finish_split head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab start x y
(path_mapped _ _ _ _ Mh Loop) GxBand LiveBand Fit BsLow ltac:(lia) KeyGap ltac:(lia) ltac:(lia) AfterLog Addr
(proj1 Fences) (proj2 Fences) Em SepX BankX LiveX ReadBandX
FinishBand))as CleanupBand.
pose proof(band_without_create input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kbX head
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab
D Mstart (Qz450.declaration_base guestAst _ s0 D) Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) InDriver
U P ltac:(rewrite Run;exact Time) Sponge (conj WarmX FieldsX) SPBand FundingBand
GoodLogX ltac:(lia) ReadBandX ltac:(lia) AfterLog LayoutX SepX BankX LiveX
ltac:(lia) Em KeyGap ltac:(lia) ltac:(lia)
CleanupBand)as NoCreate.
pose proof(band_without_paid input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kbX head
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab
D Mstart (Qz450.declaration_base guestAst _ s0 D) Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) InDriver
U P ltac:(rewrite Run;exact Time) Sponge (conj WarmX FieldsX) SPBand FundingBand
GoodLogX ltac:(lia) ReadBandX ltac:(lia) AfterLog LayoutX SepX BankX LiveX
ltac:(lia) Em KeyGap ltac:(lia) ltac:(lia)
NoCreate)as NoPaid.
pose proof(band_without_quiet input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kbX head
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab
D Mstart (Qz450.declaration_base guestAst _ s0 D) Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) InDriver
U P ltac:(rewrite Run;exact Time) Sponge (conj WarmX FieldsX) SPBand FundingBand
(ex_intro _ stopB(conj HpB(conj AlB LimB))) ReadBandX ltac:(lia) AfterLog LayoutX SepX BankX LiveX
ltac:(lia) Em KeyGap ltac:(lia) ltac:(lia)
NoPaid)as NoQuiet.
pose proof(band_without_destruct input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kbX head
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab
D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))
U P ltac:(rewrite Run;exact Time) Sponge (conj WarmX FieldsX) GoodLogX ReadBandX ltac:(lia) AfterLog LayoutX SepX BankX LiveX BsLow
Em KeyGap ltac:(lia) ltac:(lia)
NoQuiet)as NoDestruct.
pose proof(band_without_sstore input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kbX head
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab cell dir floor packet stop
D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))
U P ltac:(rewrite Run;exact Time) SPBand NibBand (ex_intro _ _ (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia))) ltac:(lia) BA ltac:(lia) Addr ltac:(lia) Len KeyX LowX PLBand ReadBandX ltac:(lia) AfterLog LayoutX SepX BankX LiveX (ScanCredit x Pr On ltac:(lia))
Em KeyGap ltac:(lia) ltac:(lia)
NoDestruct)as NoSstore.
pose proof(band_without_sload input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kbX head
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab cell dir floor packet stop
D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))
U P ltac:(rewrite Run;exact Time) SPBand NibBand (ex_intro _ _ (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia))) ltac:(lia) BA ltac:(lia) KeyX LowX PLBand ReadBandX ltac:(lia) AfterLog LayoutX SepX BankX LiveX (ScanCredit x Pr On ltac:(lia))
Em KeyGap ltac:(lia) ltac:(lia)
NoSstore)as NoSload.
pose proof(band_without_copy input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kbX head
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab
D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))
U P ltac:(rewrite Run;exact Time) Sponge WarmX ltac:(lia) AfterLog LayoutX SepX BankX LiveX (ScanCredit x Pr On ltac:(lia)) BsLow
Em KeyGap ltac:(lia) ltac:(lia)
NoSload)as NoCopy.
pose proof(band_without_balance input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kbX head
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab
D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))
U P ltac:(rewrite Run;exact Time) Sponge WarmX ltac:(lia) AfterLog LayoutX SepX BankX LiveX BsLow
Em KeyGap ltac:(lia) ltac:(lia)
NoCopy)as NoBalance.
pose proof(band_without_self input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kbX head
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab
D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))
U P ltac:(rewrite Run;exact Time) Sponge FieldsX ltac:(lia) AfterLog LayoutX SepX BankX LiveX ReadBandX
Em KeyGap ltac:(lia) ltac:(lia)
NoBalance)as NoSelf.
pose proof(band_without_logs start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab
Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) InDriver
ltac:(rewrite Run;exact Time) FundingBand ltac:(lia) (proj1(proj1 GoodLogX)) Em ltac:(lia)
NoSelf)as NoLogs.
pose proof(band_without_tstore input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab kbX
D Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver))) U P Cut ltac:(lia) AfterLog FieldsX KeyX LowX PLBand LayoutX SepX BankX LiveX
(ScanCredit x Pr On ltac:(lia)) Em ltac:(lia)
NoLogs)as RestBand.
pose proof(band_writer_reduction input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab
D Mstart U P Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) InDriver
ltac:(rewrite Run;exact Time) FundingBand DigitsBand KeyFloorBand PLBand Sponge Plx Em KeyGap ltac:(lia) ltac:(lia)
ltac:(left;left;left;right;right;right;right;right;split;reflexivity)
ltac:(left;left;apply active_key_region)
RestBand)as WritersBand.
exact(band_remaining_step input ctxt s0 k head x y bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab log buf
D Inside (path_mapped _ _ _ _ Mh Loop) Plx Em ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(left;left;left;right;right;right;right;right;split;reflexivity) Step Ix WritersBand). }
destruct(band_driver_split input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf
D U P Root At Child Visit Call Active Quiet Head Tlaunch E
ltac:(pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);destruct Prior as(_ & (i0 & h0 & k0 & j0 & hd0 & t0 & _ & _ & _ & _ & _ & _ & _ & BA & _) & _);lia)
Below (band_outer _ _ _ _ _ _ Empty InitBand) PrepBand BandReady)as(KeptBand & RowBand).
pose proof Pair as(_ & (idxB & hpB & kbB & jB & hdrB & tabB & _ & _ & _ & _ & _ & _ & _ & BAend & _) & _).
destruct(beacon_band_exit sys after tailfin bs pl rows n bo arr tx log buf cell dir floor msg fence first _ env tab
Geo BAend (JournalBound log Journal) Room Empty EndInv InitBand KeptBand RowBand)as(K24 & Kenv & Slab & Bound & Em).
pose proof(system_pm_frame input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg
D Out Site U P Time Run Pair Cell At Msg Child)as PM.
assert(LowBo:w2n bo+88<=w2n msg).
{ pose proof Prior as(_ & (idx & h & key & j & hdr & t0 & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
pose proof(proj1 EndInv)as(_ & _ & _ & _ & _ & _ & _ & _ & TX & FM & _).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);lia. }
assert(K32:memory tailfin(bo+n2w 32)%w=memory after(bo+n2w 32)%w).
{ apply KeptBand;left.
pose proof(JournalBound log Journal).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo).
rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia. }
split;[|split;[split|exact(PM env ltac:(lia) Kenv)]].
2:{ exact(PM (bo+n2w 24)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia) K24). }
2:{ exact(PM (bo+n2w 32)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia) K32). }
assert(Clear:forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
packet_clear x packet).
{ apply(packet_clear_prefix start head bs pl rows n bo arr tx log buf address msg fence first
(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop lower);[|exact Len| |].
- destruct(driver_requires_prepared after head (proj1 Ma)(reached_trans _ _ _ _ _ _ Visit Head))as(post & Prepared).
destruct(placed_cache_quiet_head input ctxt s0 k lower beacon sys fin rv
after post launch launched head endrun ret child bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
D U P Beacon First EntryFrame Time Run At Prepared Visit Call Head Drive Active Quiet Group)
as(ws & lo & hi & item & _ & _ & _ & _ & Cache & _).
pose proof(proj1 Joint)as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
exact(packet_clear_initial head bs packet ws item Cache ltac:(lia)).
- intros x Pr On Lt;destruct(ScanReady x Pr On Lt)as(Gx & (_ & _ & kb & _ & _ & Layout) & _).
exact(conj(path_mapped _ _ _ _ Mh(Qz189a.buffer_prefix_reached head x Pr))
(conj(proj1(proj1 Gx))(ex_intro _ kb Layout))).
- intros x y Pr On Step Again Lt.
pose proof(evaluate_clock _ _ _ _ Step)as Ck;change(clock y<=clock x-1)in Ck.
destruct(ScanReady x Pr On ltac:(lia))as(Gx & Sx & _).
destruct(ScanReady y (Qzf46.prefix_next _ _ _ Pr On Step) Again Lt)as(Gy & Sy & _).
intros ClearX Header NoCache.
destruct Sx as(ReadX & GoodX & kb & Kpl & KeyX & LayoutX).
destruct Sy as(_ & _ & kb2 & _ & KeyY & LayoutY).
pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_iteration,dec_clock x) (path_code _ _ (proj1 Mh) _ _ (Qz189a.buffer_prefix_reached head x Pr)) eq_refl _ _ Step)as StableKey.
change(FLOOKUP(globals y)evm_key_name=FLOOKUP(globals x)evm_key_name)in StableKey.
rewrite StableKey,KeyX in KeyY;injection KeyY as <-.
pose proof(beacon_payload_digits input ctxt s0 k beacon lower pl D U P Beacon
ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Local)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
pose proof Local as Lpl;unfold has_word in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as <-.
pose proof Pair as((_ & _ & PL & _) & (idx & hpScan & key & j & hdr & tab0 & _ & _ & J & _ & _ & _ & LogEnd & BA & _) & _).
rewrite Journal in J;injection J as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1 Joint)as(hpX & _ & _ & _ & _ & _ & LimX & BtX & TfX & FmX & MfX & FhX & _).
assert(OrderScan:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
refine(scan_packet_step start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
input ctxt s0 k sys lower x y Root (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))
U P ltac:(rewrite Run;exact Time) KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib LogEnd BA ltac:(lia)
OrderScan Len Fit B80 AfterLog Addr Pr On Step Again _ LayoutY
(ScanPast y (Qzf46.prefix_next _ _ _ Pr On Step) Again Lt) LogLow (proj1 Fences)(proj2 Fences) ltac:(lia) ScanPast ScanCredit Gy ClearX NoCache).
refine(conj LayoutX(conj Gx(conj GoodX(conj (ScanPast x Pr On ltac:(lia))(conj ReadX(conj _(conj (ScanCredit x Pr On ltac:(lia)) KeyX))))))).
exact(Qz5f7.consumer_arenas start x frame_loop lower Mstart (Qz450.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Seen (Qz189a.buffer_prefix_reached head x Pr)) ltac:(lia)). }
assert(BothExit:scan_exit_cache tailfin bs pl rows n bo arr tx log buf msg fence first packet /\
exists ep fin0,mapped ep /\selected_live bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (cache_safe_row tailfin) ep (w2n packet+96) /\
evaluate(root_finish,ep)=(None,fin0) /\state_frame tailfin=state_frame fin0).
{ apply(selected_scan_driver_exit start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr);[|intros x Pr On Lt ws item C b0 len (Seg & _);exact(Clear x Pr On Lt ws item C b0 len Seg)].
intros x Pr On Lt;destruct(FundedPast Paid)as(Past & Credit).
destruct(proj1(PrefixReady lower (N.le_refl _) Past Credit)x Pr On Lt)as(Gx & (_ & _ & kb & _ & _ & Layout) & _).
exact(conj Gx(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(ex_intro _ kb Layout))). }
destruct BothExit as(ExitCache & Selected).
destruct(Build Selected EndInv Pub (conj (conj (or_intror Slab)(conj Bound Em)) Order) Fields)as(b & final & hp & outer & sources & R & Done & Frame & Dir & Nil & SafeRows & Close).
destruct(publish_packet_keep input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)
as(a2 & f2 & c2 & b2 & p2 & A2 & T2 & B2 & O2 & D2 & E2 & K2 & G2).
destruct(publish_keep_transfer sys after tailfin before a2 f2 b2 child c2 packet p2 (proj1 Msys)
At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(DomPub & BytePub & KeepPub & KeysPub).
assert(ExitIndex:linked_block_index tailfin bs).
{ apply(beacon_exit_index head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr).
intros x Pr On Lt.
exact(conj(proj1(ScanReady x Pr On Lt))(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(proj2(proj2(ScanPast x Pr On Lt))))). }
pose proof(publish_block_index tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop
(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)
Fit Len DomPub BytePub KeepPub KeysPub ExitIndex)as AtBuilder.
enough(Joined:mark_cache_ready start sys mark bs arr packet /\joined_incorporation sys fin rv bs pl rows n bo arr cell /\linked_beacon_return before fin bs /\(forall a,scan_words start pl bo a ->memory mark a=memory before a))
by (split;[exists before,mark,packet;exact(conj Tail(conj Name(conj Inc(proj1 Joined))))|
split;[exact(proj1(proj2 Joined))|split;[exact(proj1(proj2(proj2 Joined)) Sponge AtBuilder)|
exists before,mark;exact(conj Tail(conj Inc(proj2(proj2(proj2 Joined)))))]]]).
apply Close.
pose proof(publish_scan_cache tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop dir
(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)
Fit Len DomPub BytePub KeepPub KeysPub (publish_world_key sys after tailfin before child Msys At Child Tail) ExitCache)as SeedData.
split;[left;left;reflexivity|].
split;[exact(initial_cache_enter before b bs pl tx msg fence first _ Frame SeedData)|].
intros Registered.
split;[exact(published_row_seed tailfin before b bs pl rows n bo arr tx log buf msg fence first packet sources
ExitCache SafeRows (proj1(proj2(proj1 Prior)))
ltac:(pose proof(proj1 EndInv)as(h0 & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _);lia)
ltac:(pose proof(w2n_lt stop);lia) DomPub BytePub KeepPub
(publish_world_key sys after tailfin before child Msys At Child Tail) Frame)|].
intros mid Mid Loop Good.
intros u X Hit State Headers LoopU Workspace Cache ScanKB ScanIx.
assert(Here:reached sys_body sys system_incorporate_call before).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Here (reached_trans _ _ _ _ _ _ R Mid)))as ToMid.
destruct(proj1(proj1 State))as(Y & _ & _ & _ & SourcePeers & Prot).
destruct(initialized_beacon_spans input ctxt s0 k beacon lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ First);lia) Beacon)
as(payload & hdr0 & out0 & cnt & _ & Nib & SP & LocalPl & _).
pose proof Local as Lpl;unfold has_word in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as <-.
pose proof(prior_withdrawal_catalog_pair_base sys bo arr pl rows n bs cell Pair)as
((_ & _ & PL & _) & (idx2 & h2 & key2 & j2 & hdr2 & tab2 & _ & _ & J2 & _ & _ & _ & EndLog & BA & _) & _).
rewrite Journal in J2;injection J2 as <-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(storage_index_caller start mid u (proj1 Mstart) ToMid Hit)as(call0 & addr0 & slot0 & _ & _ & _ & Addr0 & _).
destruct Cache as(LowPl & ws & item & W & Data & High).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) storage_outer_tail mid _ _
(path_code _ _ (proj1 Mstart) _ _ ToMid)ltac:(vm_compute;reflexivity) Hit));exact W. }
pose proof(scan_data_high u ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item
LoopU Data World (fun _=>High))as BodyData.
split.
2:{ intros dst val RunIdx Post Wt RowsT.
exact(protected_scan_step input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item val dst
D Root (reached_trans _ _ _ _ _ _ Here (reached_trans _ _ _ _ _ _ R (reached_trans _ _ _ _ _ _ Mid Hit)))
ltac:(rewrite Run;exact Time) U P Nib SP PL ltac:(lia) ltac:(lia)
(system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo) ltac:(lia)
(system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_buffer_alignment _ _ _ _ _ _ Geo) Workspace
ScanKB (ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0))) Prot SourcePeers LoopU Headers Data World BodyData RunIdx High Post mid W). }
refine(beacon_scan_sites start mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (scan_words start pl bo) X sources
(proj1 Mstart) ToMid Hit ltac:(change(w2n sponge_frontier)with 2701132496 in Sp;lia)
LoopU Prot _).
exact(scan_inputs_of_operations input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources
D Root (reached_trans _ _ _ _ _ _ Here (reached_trans _ _ _ _ _ _ R (reached_trans _ _ _ _ _ _ Mid Hit)))
ltac:(rewrite Run;exact Time) U P Nib SP PL ltac:(lia) ltac:(lia)
(system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo) ltac:(lia)
(system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_storage_key_bound _ _ _ _ _ _ Geo) Workspace
ScanKB (ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0)))
Prot SourcePeers LoopU
(conj Headers BodyData)).
Qed.

Theorem beacon_join_from_storage_cache input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site beacon ->
has_word beacon(strlit "pl")pl ->system_call_entry beacon_args beacon sys ->
reached Qz1e.entry_call start sys_body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog beacon bo arr pl rows n bs cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n(block_key_address bs)+64<=w2n env ->w2n env+8<=w2n bo ->
(forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+journal_bytes<=w2n env) ->
prepared_early sys lower pl bo /\(beacon_mark_cache start sys bs arr /\joined_incorporation sys fin rv bs pl rows n bo arr cell /\linked_block_index fin bs) /\
(pm_callbacks start sys lower (bo+n2w 24)%w /\pm_callbacks start sys lower (bo+n2w 32)%w) /\pm_callbacks start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(beacon_join_from_storage_words input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A & _ & (M & J & L & _) & Rest).
exact(conj A(conj (conj M(conj J L)) Rest)).
Qed.

Theorem beacon_join_from_storage_linked input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site beacon ->
has_word beacon(strlit "pl")pl ->system_call_entry beacon_args beacon sys ->
reached Qz1e.entry_call start sys_body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog beacon bo arr pl rows n bs cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n(block_key_address bs)+64<=w2n env ->w2n env+8<=w2n bo ->
(forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+journal_bytes<=w2n env) ->
prepared_early sys lower pl bo /\(joined_incorporation sys fin rv bs pl rows n bo arr cell /\linked_block_index fin bs) /\
(pm_callbacks start sys lower (bo+n2w 24)%w /\pm_callbacks start sys lower (bo+n2w 32)%w) /\pm_callbacks start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(beacon_join_from_storage_cache input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A & (_ & J) & Rest).
exact(conj A(conj J Rest)).
Qed.

Theorem beacon_join_from_storage input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site beacon ->
has_word beacon(strlit "pl")pl ->system_call_entry beacon_args beacon sys ->
reached Qz1e.entry_call start sys_body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog beacon bo arr pl rows n bs cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n(block_key_address bs)+64<=w2n env ->w2n env+8<=w2n bo ->
(forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+journal_bytes<=w2n env) ->
prepared_early sys lower pl bo /\joined_incorporation sys fin rv bs pl rows n bo arr cell /\
pm_callbacks start sys lower (bo+n2w 24)%w /\pm_callbacks start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(beacon_join_from_storage_linked input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A & (C & _) & (P24 & _) & E).
exact(conj A(conj C(conj P24 E))).
Qed.
End Qz2cfc.

Module Qz2cfd.
Import Qz1da.
Import Qz8f2.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1.
Import Parameters.
Import Qz6ad Qz1e Qz18 Qz55.
Import Qze3 Qz4ff Qz3b8 Qzf7 Qz159 Qz4f.
Import SourceSemantics.
Import Qz2ac.
Import lemmas.
Import Qz44f Qz8eb.
Import Qz31b.
Import Qzcb8.
Import Qzcc1 Qzcc3 Qzcc2.
Import alignment.
Import Qz8cc.
Import Qz3b7.
Import Qz3b4.
Import Qz321.
Import extra.
Import option.
Import Qz1393 Qz8b7.
Import asm.
Import list.
Import alist.
Import Qz2ea.
Import Qz3ba.
Import ffi.
Import Qz19b6 Qz19b5.

Import Qz176d.
Import Qz10e3.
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
Import Qz19bb.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* The bs pointer is the same at the first system entry and at any later one reached from the beacon call site. *)






Import Qz328.



(* History route: the catalog after the beacon call returns reaches the history system entry unchanged;
   otherwise sys lies after the history call (request system calls). *)
Lemma catalog_same_frame {F}(s t:state 64 F) bo arr pl rows n bs cell:
mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros Ms Me Ge De Be Hb Ct.
pose proof Ct as(_ & _ & (hp & _ & _ & _ & _ & H & _) & _).
apply(prior_withdrawal_catalog_framed s t bo arr pl rows n bs cell hp hp Ms H);
[unfold heap_ptr_at in *;rewrite Ge;exact H|split;[lia|exact(Hb hp H)]|exact De|exact Be|intros a _ _ _;now rewrite Me|intros k _;now rewrite Ge|exact Ct].
Qed.



(* Request route: a system call after the history call returns sits inside process_general_purpose_requests;
   the catalog reaches the after_history state when the history body preserves it. *)
End Qz2cfd.

Module Qz2cfe.
Import Qz55 Qze99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd65 Qzef6 Qzf0c Qzf21 Qz1763 Qze97 Qz1344 Qzf1f Qz6f5 Qz18 Qz8c Qz158 Qzd4 Qz4a Qzde Qzc08 Qzf20 Qz159 Qzd78 Qzf69 Qz321 Qz1 Qz54 Qze93 Qz81 Qz5 Qz3 Qz1d3 Qz8f Qz2c2 Qz8b1 Qzf26 Qze6f Qz1733 Qz172d.
Open Scope N_scope.
Lemma opened_empty_child_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ak child:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->frame_record child ->
child_message_links s child msg ->gas_cell s msg 152=Word first ->gas_cell s msg 160=Word ak ->
root_known_empty s first ->root_known_empty s ak ->w2n first+88<=w2n ak ->
exists hp a b,child_access_rows s hp child a b /\w2n bs<=w2n(table_address a) /\w2n bs<=w2n(table_address b).
Proof.
intros Group Fr Links AA AK Ea Ek Order.
pose proof Group as(hp & old & fresh & warm & H & Al & Limit & Bs & Tx & Fence & Top & First & _).
assert(A:load_table(memory s)msg 152=first)by(unfold load_table;unfold gas_cell in AA;now rewrite AA).
assert(K:load_table(memory s)msg 160=ak)by(unfold load_table;unfold gas_cell in AK;now rewrite AK).
destruct(empty_message_access_group s bs pl rows n bo arr tx log builder msg fence first hp
(seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ Group) H ltac:(now rewrite A)ltac:(now rewrite K))as(other & G).
destruct(scratch_child_access_rows s hp msg child other G Fr Limit (proj1 Links)(proj2 Links))as(a & b & R).
exists hp,a,b;split;[exact R|];pose proof R as(Pa & Pb & _).
rewrite Pa,Pb,(proj1 Links),(proj2 Links),A,K;lia.
Qed.






Lemma snapshot_placed_stack {F}(s x:state 64 F) child rec:
placed_stack s child ->frame_record child ->w2n rec+104<=w2n child ->globals x=globals s ->
(forall addr,addr<>(rec+n2w 24)%w ->memory x addr=memory s addr) ->placed_stack x child.
Proof.
intros(base & height & cap & fp & top & Ptr & Height & Cap & Rest) Fr Gap Gl Keep.
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
assert(W:forall off,off<=232 ->gas_cell x child off=gas_cell s child off).
{ intros off Bound;unfold gas_cell;apply Keep;intro E;apply(f_equal w2n)in E;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists base,height,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End Qz2cfe.

Module Qz2cff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1732 Qz1731 Qz172f Qz172e Qz36d Qz618 Qzaae Qzaaf Qz870 Qz621 Qzcf7 Qzaa2 Qzaa5 Qzaa3 Qzd04 Qzcf9 Qzab0 Qzcf8 Qz4e8 Qzde Qz2ec Qzd4 Qz17a Qz3e4 Qz17c Qz18 Qz23 Qz450 Qz173 Qze3 Qz1e Qz81 Qze1 Qz31e Qz5 Qz3.

Import Qzd05 Qzd0e Qzcfd Qz60f Qzd0d Qzd0b Qz63 Qz17b Qz473.
Import Qz2ac Qz4a Qz150a Qz1fd9 Qz1bd8.
Open Scope N_scope.

Import Qz89d Qz1bd8 Qz18b3 Qzf1b.


Import Qz1fe6.
Definition log_outcomes_at {F}(start en:state 64 F):Prop:=
forall ev msg a,
reached Qz1e.entry_call start depth_prepare en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
frame_record ev ->handler_frame_cells ev ->scratchStart<=w2n a ->
fresh_logs_above en ev a ->guest_arenas en ->scratch_order(w2n a)(globals en) ->
forall cell,w2n a<w2n cell ->fresh_log_field_region ev cell ->
depth_prepare_outcome_cells en cell.
End Qz2cff.
