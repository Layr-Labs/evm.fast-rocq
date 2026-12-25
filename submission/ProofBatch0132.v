From Candidate Require Import ProofBatch0096 ProofBatch0099 ProofBatch0075 ProofBatch0053 ProofBatch0044 ProofBatch0006 ProofBatch0022 ProofBatch0000 ProofBatch0100 ProofBatch0101 ProofBatch0083 ProofBatch0013 ProofBatch0002 ProofBatch0001 ProofBatch0121 ProofBatch0021 ProofBatch0038 ProofBatch0057 ProofBatch0004 ProofBatch0062 ProofBatch0123 ProofBatch0124 ProofBatch0126 ProofBatch0120 ProofBatch0007 ProofBatch0084 ProofBatch0056 ProofBatch0003 ProofBatch0128 ProofBatch0039 ProofBatch0097 ProofBatch0110 ProofBatch0111 ProofBatch0098 ProofBatch0089 ProofBatch0011 ProofBatch0063 ProofBatch0069 ProofBatch0073 ProofBatch0034 ProofBatch0055 ProofBatch0030 ProofBatch0088 ProofBatch0125 ProofBatch0064 ProofBatch0010 ProofBatch0014 ProofBatch0131 ProofBatch0023 ProofBatch0072 ProofBatch0035 ProofBatch0024 ProofBatch0129 ProofBatch0068 ProofBatch0059 ProofBatch0094 ProofBatch0060 ProofBatch0071 ProofBatch0081 ProofBatch0104 ProofBatch0076 ProofBatch0080 ProofBatch0082 ProofBatch0065 ProofBatch0078 ProofBatch0036 ProofBatch0032 ProofBatch0091 ProofBatch0095 ProofBatch0092 ProofBatch0087 ProofBatch0061 ProofBatch0070 ProofBatch0115 ProofBatch0130 ProofBatch0122 ProofBatch0051 ProofBatch0029 ProofBatch0066 ProofBatch0127 ProofBatch0113 ProofBatch0086 ProofBatch0025 ProofBatch0067 ProofBatch0090 ProofBatch0119 ProofBatch0106 ProofBatch0049 ProofBatch0042 ProofBatch0118 ProofBatch0052 ProofBatch0107 ProofBatch0116 ProofBatch0112 ProofBatch0040 ProofBatch0077 ProofBatch0031 ProofBatch0043 ProofBatch0054 ProofBatch0103 ProofBatch0012 ProofBatch0085 ProofBatch0041 ProofBatch0048 ProofBatch0027 ProofBatch0117 ProofBatch0058 ProofBatch0015 ProofBatch0016 ProofBatch0037 ProofBatch0028 ProofBatch0045 ProofBatch0050.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Ascii.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz3480.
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
Import Qz229a Qz2437 Qz2451 Qz1862 Qzd54 Qz8b7 Qzd4 Qz2c5 Qz1 Qz24f7 Qz250d Qz250f Qz1c2a Qz1a9 Qz4a Qzde Qz23 Qzd52 Qz1c2b Qz24eb Qz18 Qz2f4a Qz2ac Qz5d5 Qzf5e Qz81 Qz11c8 Qz54 Qz300c Qz300d Qz300e Qz30d9 Qz300a Qz3182 Qz2f4b Qz30ba Qz2efd Qz308e Qz30b5 Qze3 Qz5 Qz1cf9 Qz1e Qze8a Qz8f2 Qz63.
Import Qz32d6 Qz182f Qzf0d Qz670.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_creation_throw (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u w last e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning w bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
memory last watch=memory w watch.
Proof.
intros D start builder RX Reg Word JL BL WL WH U P Root Rd Body Cut Journal (Bank & Quiet & Words & Ix & Pack) Launch Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(launch_tables_at_live w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:indexed_start_for w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(indexed_exception_for msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Name) & At & Frame & Pre & Data).
destruct(prelude_frame_tables w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Cms:has_word s(strlit "cm")m)by(unfold has_word;rewrite Name;exact Cm).
assert(CellS:gas_cell s m 32=panSem.Word ca)by(unfold gas_cell;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
rewrite(f_equal fst Data:memory last=memory z).
rewrite(history_creation_prelude X base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre
(preserve_reservations_frame w s _ _ _ _ _ Frame X RX) Reg Word JL BL WL WH).
now rewrite(f_equal memory Frame:memory s=memory w).
Qed.

Lemma history_creation_open (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning w bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(None,mid) ->
exists child z last rv,reached frame_dispatch_call a open_target z /\
start_bindings z ev rec child(n2w 2) /\scalar_locals z(strlit "csnap"::resume_args) /\
guest_arenas z /\(creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z /\memory z watch=memory w watch) /\
launch_for z msg /\evaluate(open_target,z)=(Some(panSem.Return rv),last) /\state_frame mid=state_frame last.
Proof.
intros D start builder RX Reg Word JL BL WL WH U P Root Rd Body Cut Fr Gap Journal (Bank & Quiet & Words & Ix & Pack) Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(normal_sc_open w mid ev rec(proj1 Mw)(proj2(launch_forget w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child & s & z & caller & last & rv & Same & Seed & Kind & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(rebind_launch_for w s msg Frame Seed Launch)as Start.
destruct(launch_tables_at_live s bs pl rows n bo arr tx log builder msg fence first Start
(lookup_indexes_frame w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:prelude_indexed s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(indexed_prelude_parent input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base (qbb_frame e w s ev rec Frame Bank) Pre))as Iz.
pose proof(creation_prelude_packet bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(creation_above a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q & W).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj
(creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO Exit))))))).
{ split.
- pose proof(proj1(dispatch_table_bounds input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path (proj1 T) J))as Order.
refine(conj Iz(conj Q(conj W(conj(indexed_transfer_lookup z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(packet_reservations_trans a w z _ _ _ _ _ _ Pack
(packet_reservations_trans w s z _ _ _ _ _ _ (packet_reservations_frame w s _ _ _ _ _ _ Frame) Step)).
- rewrite(history_creation_prelude X base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre
(preserve_reservations_frame w s _ _ _ _ _ Frame X RX) Reg Word JL BL WL WH).
now rewrite(f_equal memory Frame:memory s=memory w). }
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a open_target z _ D Root Visit (proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path (proj1 journal_globals_fixed)))J)).
- unfold has_word;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)].
- unfold has_word;rewrite Names by (right;left;reflexivity);exact MarkS.
- unfold has_word;rewrite Names by (right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End Qz3480.

Module Qz3481.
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
Import Qz2373 Qz229a Qz2437 Qz2450 Qz298a Qz2458 Qz2452 Qz24c5 Qz2a58 Qz23e6 Qz22eb Qz182f Qz1f3a Qzd54 Qz8b7 Qzd4 Qz2c5 Qz3 Qz17c Qz60f Qz1 Qz250d Qz1218 Qz150a Qz172e Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz8b1 Qz23 Qzd52 Qz3de Qz18 Qz186f Qz2ac Qz5d5 Qz1ec9 Qze1 Qzf5e Qz81 Qz11c8 Qz54 Qz300c Qz30d9 Qz3025 Qz30ba Qz317c Qz317d Qz317e Qz317f Qz2efd Qz308e Qz30b5 Qz30ce Qze3 Qz5 Qz1cf9 Qz12ab Qz1e Qze8a Qz159 Qz1c7 Qz8c5 Qz63.
Import Qz347c Qz347b Qz3480 Qzf0d Qz300a Qz670 Qz8f2 Qz1862.
Import Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma history_creation_child base len watch input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_frame_start)entry ->
runtime_tables_owning entry bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory entry watch=memory pre watch ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->readable_key bs tx msg fence first entry recipient ->
memory final watch=memory pre watch.
Proof.
intros D start U P R RX Reg Word JL BL WL WH Old Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(proj2(history_paid_start pre bs pl rows n bo arr tx log builder msg fence first watch WL WH entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) Key)as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
pose proof(preserve_reservations_frame entry p _ _ _ _ _ E X RX)as RP.
refine(history_paid_prologue pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed (eq_trans(f_equal(fun x=>memory x watch) E)Old)) Body Flow Cut _
(history_paid_dispatch pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k p child D Visit Act Fr Low)).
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
- intros site s args b ls rt Reach Here Enter outcome t Call Good Prev.
split.
2:{ exact(eq_trans(proj2(history_switch_word X base len watch builder input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit RP Reg Word JL WH Body Cut Act Fr (eq_trans(Cells _ _)Ptr)
(proj1 Seed) ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
Key site s args b ls rt Reach Here Enter outcome t Call Good))(proj2 Prev)). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Lemma history_creation_target (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u e z last:S) ev rec bs pl rows n bo arr tx log buf msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached frame_dispatch_call a open_target z ->
start_bindings z ev rec m(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
launch_for z msg ->evaluate(open_target,z)=(Some(panSem.Return v),last) ->
memory last watch=memory z watch.
Proof.
intros D boot builder RX Reg Word JL BL WL WH U P Site DRun Time Fr Sep J0 Reach (_ & Ez & Cz & Cm & Kind) Sc Arena (Bank & _ & _ & Ix & Pack) Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(launch_tables_at_live z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl & Floor & cm & ca & sender & sp & fp & Cm0 & Target & K & From & Sender & _ & _ & Room & Ptr & _).
unfold has_word in Cm0;rewrite Cm in Cm0;injection Cm0 as <-.
destruct(executing_scratch_ptr z ev rec(proj1(proj1 Bank)))as(top & H & Bound0 & Cap).
rewrite Ptr in H;injection H as <-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_packet_site frame_dispatch_call a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & Other & Call & End).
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
destruct(prelude_frame_tables z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach (proj1 journal_globals_fixed));exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper;[exact From|rewrite frame_slot_offset by lia;lia]. }
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender
(preserve_reservations_trans z op entry _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)) Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At DRun Call)).

assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
assert(Id:switch_heap entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Te)))as Fields.
unfold remaining_links;split;apply Fields;cbn[tx_rows List.In];tauto. }
rewrite(f_equal fst End:memory last=memory final).
assert(Below:w2n watch<scratchStart).
{ destruct(proj1 Tbl)as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & Top & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
rewrite <-(Lower watch Below).
exact(history_creation_child entry bs pl rows n bo arr tx log buf X msg fence first base len watch input ctxt s0 k lower entry final child cr m sender ca out
D U P Entry (proj1 Switch X (preserve_reservations_frame z op _ _ _ _ _ E X (proj1(Pack X RX)))) Reg Word JL BL WL WH eq_refl
Call TimeE Low Act C Fc Bottom Gap Link Order Fresh (conj Te Id) Journal Sent To SenderEntry (or_intror Ke)).
Qed.

Import Qz1c2b Qz1c2a Qz2f4b.
Lemma history_creation_sc (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log buf msg fence first r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(r,mid) ->
(r=None \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
memory mid watch=memory w watch.
Proof.
intros D start builder RX Reg Word JL BL WL WH U P Root Rd Body Cut Fr Gap Journal Live Launch Run Cases.
pose proof(proj1(proj2(proj2(proj2(proj2 Live))) X RX))as RW.
destruct Cases as[->|(ex & ->)].
- destruct(history_creation_open X base len watch input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first
D RW Reg Word JL BL WL WH U P Root Rd Body Cut Fr Gap Journal Live Launch Run)
as(child & z & last & rv & Vis & Bind & Keys & Ga & (Lz & Kept) & SeedZ & Call & Exit).
rewrite(f_equal memory Exit:memory mid=memory last).
exact(eq_trans(history_creation_target X base len watch input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log buf msg fence first child rv
D RX Reg Word JL BL WL WH U P Root Body Cut Fr Gap Journal Vis Bind Keys Ga Lz SeedZ Call)Kept).
- exact(history_creation_throw X base len watch input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first ex
D RW Reg Word JL BL WL WH U P Root Rd Body Cut Journal Live Launch Run).
Qed.
End Qz3481.

Module Qz3482.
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
Import Qz2ef Qz238f Qz229a Qz2437 Qz22eb Qz182f Qzd54 Qz8b7 Qz3 Qz1 Qz1c1f Qz2ee9 Qz2502 Qz2ec4 Qz1c2a Qz2ebb Qz16fc Qz1a9 Qzde Qzfc Qzd52 Qz473 Qz1f22 Qz18 Qz186f Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz54 Qz2efe Qz32b2 Qz1c4d Qz301c Qz333e Qz2f51 Qz30ba Qz2f52 Qz1483 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz8f2.
Open Scope N_scope.
Import Qzf0d Qz670 Qz3336.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_nonce_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args.
Proof.
intros D start builder RA Reg Cell JL BL WL WH Below U P Site R DRun Low M Fr Gap branch h root Kind At Journal (child & Packet)
site args Here x p ls rt r z Route (Live & Bundle) Enter Body Fl.
split;[exact(creation_nonce_live input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal (ex_intro _ child Packet)
site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank & Quiet & Words & Ix & Pack).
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
destruct(contract_at_live x child bs pl rows n bo arr tx log builder msg fence first
(contract_gas_for h x child msg Packet Gas Names) Ix)as(Tables & Floor & sender & Sender & Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[Qz238f.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz22eb.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz182f.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
rewrite <-Bundle.
exact(history_nonce_word X base len watch input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time
(owning_state_frame x c _ _ _ _ _ X eq_refl (proj1(Pack X RA))) Reg Cell JL BL WL WH).
Qed.

Lemma creation_watch_to_start (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
Q t \/exists m last,reached gc_body en gc_rest2 m /\Q m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last /\
(exists child,contract_for m child msg) /\
(forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation(before_mark sc_mark gc_rest2)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder RA Reg Cell JL BL WL WH Below U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
assert(Sender:named_sender en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10 (split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached gc_body en gc_rest1 w ->receipt_entry msg a w ev).
{ intros w At;exact(proj2(receipt_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached gc_body en branch h ->(branch=gc_col \/branch=gc_rest2) ->
exists child,contract_for h child msg).
{ intros branch h At Kind;refine(receipt_nonce_path msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(receipt_warmed_index msg a w s ev (path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(creation_nonce_watch X base len watch input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D RA Reg Cell JL BL WL WH Below U P Site R Body Low M Fr Gap)as Nonce.
destruct(watch_to_nonce_sites X base len watch input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D RA Reg Cell WL Below U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col (or_introl(conj eq_refl eq_refl)) At Journal (Contract _ _ At (or_introl eq_refl)))
Run Flow)as[Done|(m & last & Visit & Live & Tail & End)].
- now left.
- pose proof(Contract _ _ Visit (or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce gc_rest2 m _ (or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End Qz3482.

Module Qz3483.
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
Import Qz229a Qz21c0 Qz2e9 Qz10ff Qz8b7 Qz1005 Qzd7f Qz1623 Qze4b Qze49 Qz3 Qz1 Qz1c1f Qz1c2c Qz2ee9 Qz1c2a Qz2508 Qz1197 Qz450 Qz16fc Qz1a9 Qzde Qzfc Qz23 Qzd52 Qz473 Qz1b26 Qz477 Qze0 Qz18 Qze89 Qz2ac Qz5d5 Qz630 Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz301e Qz3482 Qz2f44 Qz30ba Qz1483 Qze3 Qz5 Qz1cf9 Qz1010 Qz1e Qz8f2 Qz1b4c Qze4a.
Open Scope N_scope.
Import Qzf0d Qz670 Qz3336.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Lemma creation_child_watch watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "child_message")args.
Proof.
intros D start builder Below U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route (Live & Bundle) Enter Body Fl.
split;[exact(creation_child_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix & Quiet & Words & Idx & Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz450.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(child_message_globals(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & _ & _ & _ & Gm).
change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
exact(eq_trans (Keep watch Below) Bundle).
Qed.

Lemma creation_launch_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
Q t \/exists h z w last v,reached gc_body en gc_rest2 h /\Q h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\Q w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start RA Reg Cell JL BL WL WH Below U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(creation_watch_to_start X base len watch input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca
D RA Reg Cell JL BL WL WH Below U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h & z & At & Bank & Rest & Exit & Info & Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->launch_flow v ->Q pre).
{ intros pre v Prefix Good.
refine(creation_checked_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h pre _ v tail_effect
tail_pointer_check Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(creation_child_watch watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first sc_mark gc_rest2 site args
D Below U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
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
exact(creation_watch_data a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below z t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(creation_watch_data a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre w Fr Gap
(eq_sym Data) _ _ (Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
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
End Qz3483.

Module Qz3484.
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
Import Qz2376 Qz229a Qz242a Qz1862 Qz22eb Qz2351 Qz269e Qz21c0 Qz8b7 Qzd4 Qz1 Qz1c1f Qz2eb6 Qz2ee9 Qz2eb4 Qz1c20 Qz189f Qz16fc Qz1a9 Qz127b Qz23 Qz1b4b Qzd52 Qz473 Qz1aff Qz1bed Qz477 Qz1c2b Qz24eb Qz24f3 Qz18 Qz1374 Qz2ac Qz5d5 Qze93 Qz81 Qz54 Qz55 Qz2f57 Qz3008 Qz300a Qz2f45 Qz3481 Qz3483 Qz3000 Qz1981 Qze3 Qzf0d Qz5 Qz670 Qz1e Qz8f2 Qz2eb5 Qz63.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Lemma creation_word_exit (owns:word 64->N->Prop) base len watch root stack tail l input ctxt s0 k lower(a u e t:S) ev rec bs pl rows n bo arr tx log msg fence first buf d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first owns ->owns base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
(forall pre rr,evaluate(creation_prefix d,e)=(rr,pre) ->launch_flow rr ->memory pre watch=memory a watch) ->
memory t watch=memory a watch.
Proof.
intros D start builder RA Reg TrackedCell JL BL WL WH Below Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain (_ & _ & Setup) Run Flow Sender EarlyB.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
pose proof(creation_packet_prefix_at root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- exact(EarlyB t _ Early eq_refl).
- destruct(Prefix pre None Pre Logic.I)as(Fields & Cells & Words & Ix & Pass).
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:quiet_cells a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _ (f_equal (@memory_globals HostMemory.HostMemory) Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(packet_reservations_trans a pre en _ _ _ _ _ _ Pass (packet_reservations_frame pre en _ _ _ _ _ _ Eq))as Pn.
assert(Ben:memory en watch=memory a watch).
{ rewrite(f_equal memory Eq:memory en=memory pre);exact(EarlyB pre None Pre Logic.I). }
assert(Step:forall rr,evaluate(gc_body,en)=(rr,mid) ->finish_or_error rr ->
memory mid watch=memory a watch /\
(startup_stack mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _ (conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(creation_launch_watch owns base len watch input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca
D RA Reg TrackedCell JL BL WL WH Below U P Site Rh Body Low Men Gap Seed Arg Key Link Journal (conj Init Ben) BodyRun Good)
as[(((((St & _) & _) & _) & _) & Done)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:create_flow rr).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(receipt_child_launch input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V (proj1(proj1(proj1(proj1 Live)))) Call Rest F)as Launch.
split;[|right;destruct Cases as[(_ & Ret)|(_ & Err)];auto].
rewrite(f_equal memory Exit:memory mid=memory last), <-(proj2 Iw).
refine(history_creation_sc owns base len watch input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log buf msg fence first v
D RA Reg TrackedCell JL BL WL WH U P Site (reached_trans _ _ _ _ _ _ Rh (reached_trans _ _ _ _ _ _ V Call)) Body Low Fr Gap Journal (proj1 Iw) Launch Test _).
destruct Cases as[(-> & _)|(-> & Err)];auto. }
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
+ rewrite(f_equal memory Back:memory t=memory mid);exact(proj1(Step _ Throw eq_refl)).
+ set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1c20.frame_set_var mid _ val _).
rewrite(f_equal memory Back:memory t=memory w).
destruct(Step _ Call Logic.I)as(Bmid & Alt).
rewrite <-Bmid, <- (f_equal memory F:memory post=memory mid).
destruct Alt as[St|[E|(ex & E)]].
* assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
exact(refund_below_scratch post w
(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
(startup_stack_data mid post ev rec (f_equal (@memory_globals HostMemory.HostMemory) F) St) Tail Go) watch Below).
* injection E as H;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
rewrite(Qz1b4b.started_skip post w ret Hs Tail);reflexivity.
* discriminate E.
Qed.
End Qz3484.

Module Qz3485.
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
Import Qz22eb Qz8b7 Qzd4 Qz3 Qz450 Qz189f Qz16fc Qz44f Qz1a9 Qz480 Qz127b Qz23 Qzd52 Qz473 Qz1be1 Qz41a Qz24eb Qz24f3 Qz1bee Qz18 Qz1374 Qz1c4d Qz2ac Qz5d5 Qze93 Qz81 Qz54 Qz55 Qz2f47 Qz2f45 Qz2f56 Qz3484 Qz3337 Qz3470 Qz1981 Qze3 Qzf0d Qz5 Qz670 Qz1cf9 Qz1e Qz8f2 Qz2eb5 Qz129f Qz129d Qz8c5 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_creation_dispatch_word (owns:word 64->N->Prop) base len watch root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first buf op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first owns ->owns base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
(op=240 \/op=245) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
memory u watch=memory a watch.
Proof.
intros D start builder RA Reg Cell JL BL WL WH Fetch U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(executing_scratch_ptr a ev rec(proj1 X))as(sp & _ & Lo & Hi).
pose proof RA as(hp & _ & _ & _ & _ & _ & Top & _ & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Top.
assert(Below:w2n watch+8<=scratchStart)by lia.
assert(Step:forall e t r,reached frame_dispatch_call a (function_body(opcode_decl op))e ->
state_frame e=state_frame a ->evaluate(function_body(opcode_decl op),e)=(r,t) ->finish_or_error r ->
memory t watch=memory a watch /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->startup_stack t ev rec)).
{ intros e t r At Eq Run Flow.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl op)=creation_handler d)by(rewrite Kind;destruct d;reflexivity).
rewrite Decl in At,Run.
pose proof(Ready d e Kind At Eq)as Ctx.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site At))as Me.
pose proof(proj2(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low (proj1 X) Fr Gap Pb Arena (proj1(proj2(proj2 Layout))) Target Link Init Journal Fields Links d e At Eq))as Sender.
split.
2:{ intros ex Bad;subst r.
destruct(creation_op_parent input ctxt s0 k lower a u e t d ev rec _ D U P Site At Body Low
Me Fr Gap Ctx Run eq_refl)as[(((St & _) & _) & _)|((v & Bad) & _)];[|discriminate Bad].
exact(proj1 St). }
refine(creation_word_exit owns base len watch root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first buf d r
D RA Reg Cell JL BL WL WH Below Journal U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender _).
intros pre rr RunP Fl.
pose proof(proj1(proj2(proj2 Layout)))as Ix.
pose proof(proj1 X)as Ex.
pose proof(proj1 Layout)as Floor.
pose proof(proj1(proj2 Layout))as Order.
pose proof Eq as Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.

assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(proj2(history_creation_setup owns base len watch input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site At Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))
(owning_state_frame a e _ _ _ _ _ owns Ea RA) Reg Cell WL WH pre rr RunP Fl))as W.
unfold gas_cell in W;rewrite(proj1 WORD_ADD_0)in W.
rewrite W,(f_equal memory Ea:memory e=memory a);reflexivity. }
refine(launch_handler_word op a u ev rec lower watch ltac:(cbn[List.In];intuition congruence) Fetch Ma Fr Gap
(N.le_trans _ _ _ Lo Hi) Below Body Low _ _).
- intros e t rv At Eq Run _;exact(proj1(Step e t _ At Eq Run Logic.I)).
- intros e t ex At Eq Run _;destruct(Step e t _ At Eq Run eq_refl)as(W & St).
destruct(St ex eq_refl)as(A & C & Em & _);auto.
Qed.
End Qz3485.

Module Qz3486.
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
Import HostMemory.
Import Qz207c Qz223b Qz208f Qz1f4d Qz3 Qz1cea Qz450 Qz1a9 Qz1b3 Qzde Qz480 Qz23 Qz15aa Qz18 Qz46f Qz10 Qz3395 Qz347e Qz3477 Qz2f7a Qz31b3 Qz2f7e Qz12ab Qzc Qz3b9 Qz63.
Import Qzd65 Qz22e9 Qz20b3 Qz22eb Qz26ec Qz8b7 Qz1e6f Qz114a Qz188a Qz189f Qz1b4 Qz3d1 Qz8b1 Qz127b Qz1aac Qzf Qz1da Qz1374 Qz1b65 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz31db Qz2c04 Qz346d Qz346e Qz3076 Qz234e Qz3061 Qz234d Qz24bc Qz248c Qz2fa5 Qz306b Qz3068 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159 Qz2e95 Qz22e7 Qz4f.
Import Qz347f Qz3485 Qz2ef1 Qz207e Qz2f46 Qz2f45 Qz1cfb Qzd4 Qz16fc Qz2eb5 Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma history_creation_ready input ctxt s0 k (head a b:state 64 HostMemory.HostMemory) Live lower (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start (lower+1) ->saved_pair_words Qz1e.entry_call start (lower+1) ->
reached Qz1e.entry_call start driver head ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x) ->
bb_aw_head start (lower+1) ->all_creation103 start (lower+1) ->
history_dispatch_edge Live head a b lower ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->(w2n op=240 \/w2n op=245) ->evaluate(frame_dispatch_call,a)=(None,b) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer a ev ->guest_arenas a ->
forall d e,w2n op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec.
Proof.
intros D start U P Root Heads Warm Cr (x & pc & Prefix & Past & On & Run & Again & Time & -> & Pc & NC) Site Fetch No Op Body ev rec Ex Fr Gap Buf Arena d e Kind Hit Eq.
assert(Writer:List.In(w2n op)packet_writers)by(destruct Op as[->| ->];unfold packet_writers;cbn[List.In];auto 20).
set(y:=leave_dispatch(dec_clock x)b pc)in *.
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Origin.
pose proof(creation_handler_facts input ctxt s0 k (lower+1) D U P Warm Cr head x y j Root Prefix On Run Again ltac:(lia)
(Heads x Past On ltac:(lia)) W pc b op AS (NC j) N1 N2 ltac:(intros[I _];contradiction) NK Pc Origin Body eq_refl Fetch Op Arena ev rec Ex Fr Gap Buf)as Ready.
exact(proj1(proj2(Ready d e Kind Hit (reached_trans _ _ _ _ _ _ Origin Hit) Eq))).
Qed.

Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>covered_reads dir (w2n arr+128) (w2n tx) sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
history_frozen x dir (w2n tx) parts records zones index /\
(forall b len,(sel b len /\w2n arr+128<=w2n b /\w2n b+len<=w2n tx) ->
forall a,contained_word b len a ->memory y a=memory x a).

Theorem history_creation_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start (lower+1) ->saved_pair_words Qz1e.entry_call start (lower+1) ->
reached Qz1e.entry_call start driver head ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl.
intros a b op Edge0 At Fetch No Kind E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
destruct Bound as(hp & parts & records & zones & index & H & Frozen & Span).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own & Lo & Hi).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(warm_links_from_rows a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a (lower+1) M (Qz450.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & _ & Launch & _).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(_ & Cr & Warm & _).
pose proof(history_creation_ready input ctxt s0 k head a b L lower op D U P Root (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_ & JL & BO & _).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(proj2(proj1 Live) bs tx Bs Ts)as(Fields & TxRows & _).
refine(history_creation_dispatch_word owns c len addr root stack tail l input ctxt s0 k (lower+1) a b ev rec bs pl rows n bo arr tx log msg fence first buf (w2n op)
D R (Incl c len Own) WordIn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fetch U P Site Kind E ltac:(lia) Nest Xa Arena BufA Layout
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Res Ready _ _ Jname Fields TxRows).
- rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Child)).
- intros h0 P0.
destruct(rebase_child_rows_to_runtime a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite A,(proj1 Child);apply load_cell_word|exact Ra].
Qed.
End History.
End Qz3486.

Module Qz3487.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8b7 Qzd4 Qz3 Qz1 Qz1393 Qz44f Qzde Qz1b76 Qz1da Qz5d5 Qz611 Qz81 Qz8b8 Qz3220 Qz3257 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qz8f2 Qz1b95 Qz60e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem history_prepared_credit input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
w2n sponge_frontier<=w2n bs ->
exists post frame rec fee,
reached (function_body guestFn_process_unchecked_system_transaction)sys prepared post /\
(exists last,evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last)) /\
frame_record frame /\w2n rec+104<=w2n frame /\singleton_root post frame rec /\
spendable post frame+fee=30000000.
Proof.
intros D start At U P Cut Run Prior Cache Lo Sponge.
destruct(system_cache_open input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Prior Cache Lo)
as(en & after & last & frame & msg & te & fence & first & Site & Tail & Exec & Time & Names & Layout & Packet &
Link & Env & PaidA & Handle & ArgsA & Caller & tx & log & buf & Bound & J & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Wa & Records & Prefix).
set(builder:=BuilderKeyBuffer buf)in *.
assert(Un:unpaired_releases_from Qz1e.entry_call start (lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:saved_pair_words Qz1e.entry_call start (lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(function_body guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_return_time _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(initialized_preparation_meter input ctxt s0 k after frame lower D Un Pn (reached_trans _ _ _ _ _ _ At Prep) ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))
as(m & rec & g & Fund & Msg & Root & Zero & Left & Spill & Iff & value & Pot & Rate).
rewrite Link in Msg;injection Msg as <-;change(gas_cell after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as <-.
destruct(system_child_preparation_fields_gas input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut) Layout Link Env ArgsA Wa (conj Lo Bound) Sponge Handle Exec)as(raised & finish & Exit & Normal).
destruct raised.
{ change(cell_nat after frame 64<3000)in Normal;unfold cell_nat in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup & Preserved & fee & F & Pay & S).
pose proof(Preserved rec Root)as Rt.
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold cell_nat in *;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
destruct Exit as(post & Path & Same & Up).
destruct Layout as(Fr & _ & r & Cur & Gap).
rewrite(proj1(proj2 Root))in Cur;injection Cur as <-.
exists post,frame,rec,fee.
split;[exact(reached_trans _ _ _ _ _ _ Child Path)|split;[now exists last|]].
split;[exact Fr|split;[exact Gap|split;[exact(singleton_root_frame finish post frame rec Same Rt)|]]].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Same:memory post=memory finish);exact Balance.
Qed.
End Qz3487.

Module Qz3488.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz2b47 Qz2092 Qz1f4f Qz1c3 Qz3 Qz1393 Qz1898 Qz44f Qz8b1 Qz23 Qz31b Qz3de Qze64 Qze0 Qz18 Qz26e9 Qz1da Qz2e5 Qz2ac Qz5d5 Qz1b98 Qzd78 Qze1 Qz81 Qz8b8 Qz3220 Qz3487 Qz1dc1 Qz321 Qz60b Qze3 Qz5 Qz1e Qz8f2 Qz142d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_system_meter input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell launch launched child head tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out(function_body guestFn_process_unchecked_system_transaction)sys ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock fin ->evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
entry_cache start sys bs arr ->w2n bs+80<=w2n(block_key_address bs) ->w2n sponge_frontier<=w2n bs ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail launch ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
reached process_launch_tail launch driver head ->
metered_head(initial_frames head) /\root_structure head /\root_operand_placement head /\beacon_packet_fields head.
Proof.
intros D start U P Out To Sys Cut Run Prior Cell Cache Lo Sponge Site Active Quiet Tables Call Head.
destruct(history_prepared_credit input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Sys U P Cut Run Prior Cache Lo Sponge)
as(post & frame & rec & fee & Ready & (last & Done) & Fr & Gap & Root & Balance).
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u & fin0 & Path & Launch & _ & End).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as C.
pose proof(unique_system_launch sys u launch C Launch Site)as Eq;subst u.
rewrite Call in End;injection End as E1 E2;subst frame fin0.
pose proof(reached_return_time _ _ _ _ Site)as Time;rewrite Run,Call in Time;cbn[snd]in Time.
pose proof(evaluate_clock _ _ _ _ Call)as T.
pose proof(path_clock_bound _ _ _ _ Ready)as Up.
pose proof(reached_return_time _ _ _ _ Ready)as Post;rewrite Run,Done in Post;cbn[snd]in Post.
destruct(launch_buffer_at_quiet_driver input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell post launch launch launched child head
D U P Out To Sys Cut Run Prior Cell Ready ltac:(pose proof(evaluate_clock _ _ _ _ Done);lia) Path eq_refl Site
ltac:(lia) Active Quiet Call Head)as(_ & _ & _ & Place & Align & Fields).
destruct(raised_transaction_cut _ _ _ U P)as(Un & Pn).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Here.
destruct(launch_driver_table_path input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log builder msg fence first
D Un Pn Here ltac:(lia) Active Tables Call)as(en & mid & ret & actual & final & value & _ & Entry & Body & Visit & Eq & _).
assert(actual=head)by exact(unique_system_driver sys actual head C (reached_trans _ _ _ _ _ _ Site Visit)(reached_trans _ _ _ _ _ _ Site Head)).
subst actual.
pose proof(installed_frame_words input ctxt s0 k _ _ launch(strlit "evm_empty") D Here ltac:(cbn;auto))as Empty.
destruct(prepared_quiet_driver_credit post launch en mid head child rec ret fee
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Ready)) Empty (path_mapped _ _ _ _ M Here)
Fr Gap Root Balance Path Quiet Entry Body Eq)as(Single & _ & credit & Pot & Max).
split;[refine(meter_initial head _ Align);exists credit;split;[exact Pot|lia]|].
split;[exists child,rec;exact Single|exact(conj Place Fields)].
Qed.
End Qz3488.

Module Qz3489.
Import Qz31da.
Import Qz3076 Qz31d5 Qz2c04 Qz31db Qz3068 Qz31de.
Import BBCopy Qz31b.
Import Qze3 Qz54 Qz2f01.
Import Qz31ef.
Import Qz31ee.
Import Qz31e5.
Import Qz31f2.
Import Qz26ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz1f4d Qz8b7 Qzf0c Qz46c Qz46d Qz1 Qz1e6f Qz464 Qz44f Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz15aa Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz55 Qz2fba Qz305f Qz305d Qz2f9d Qz234e Qz3059 Qz3061 Qz234d Qz2467 Qz2f9a Qz303c Qz30e4 Qz30ea Qz30e9 Qz2faa Qz2fac Qz2e2c Qz15bf Qz1dc1 Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz22e7.
Import Qz3193 Qz2f7a Qz316a.
Import Qz206a Qz31b2.
Import Qz31b3 Qz306b Qz3060.
Import Qz31f3 Qz31d9 Qz31f0 Qz4f Qz23 Qz2097 Qz2092 Qz20f8 Qzf46 Qz2ac.
Import Qz3 Qze97 Qz3264 Qz3265 Qz3266 Qz3268 Qz3269 Qz326b Qz3270 Qz328d Qzd52.
Import Qz328e Qz328f Qz189a.
Import Qz234c.
Import Qz3290.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

(* The writer induction of the history driver, for any head whose earlier
   prefixes are metered. *)
Lemma inflight_dispatch input ctxt s0 k (s:state 64 HostMemory.HostMemory) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached Qz1e.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s)) ->
payment_meter_origin s lower L ->
(forall cut,lower<=cut ->payment_meter_origin s cut L ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin L s a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a cut ->cache_clear_of sel a) ->
forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
(writer_reads arr tx dir owns) x) ->
(writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) start s lower ->
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) s lower lower /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a lower ->cache_clear_of sel a).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel0 Limits Supply.
assert(Map:mapped start)by exact(conj Code(declaration_domain guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,runtime_tables_owning x bs tx msg fence first owns ->local_block x).
{ intros x(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
exists bs;split;[exact Bs|change(w2n heap_limit)with scratchStart in Hi;lia]. }
assert(After:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & JEnd & Gap & Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Facts:forall cut,lower<=cut ->payment_meter_origin s cut L ->
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) s lower (cut+1) ->(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,payment_origin L s a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a cut ->cache_clear_of sel a)).
{ intros cut Le Fuel Dispatch.
assert(Uc:unpaired_releases_from Qz1e.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words Qz1e.entry_call start cut)
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->cut<=clock b ->payment_origin L s a (cut+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End (pre & Prefix & Guard & Tick & Same & Hist) Live Writer
wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia)
(ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist))))) Live Writer wide Choice More
steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(history_creation_bindings bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc (fun h H=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt (fun T=>Entry ltac:(lia)) Fuel DispatchAt)as Step.
destruct(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc (fun h H=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt (fun T=>Entry ltac:(lia)) Fuel Step DispatchAt)as(Regions & Heads).
destruct(Seeds cut Le)as(_ & _ & _ & _ & Light & LaunchReady & Layout & Clean).
assert(Uc1:unpaired_releases_from Qz1e.entry_call start (cut+1))
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:saved_pair_words Qz1e.entry_call start (cut+1))
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->runtime_tables_owning y bs tx msg fence first owns /\
runtime_message_tables y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links y).
{ intros y ((R & Link) & _);exact(conj(proj1 R)(conj(runtime_subset y bs tx msg fence first _ owns (proj1 R) Sub)Link)). }
destruct(history_storage_motion input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L
D At Uc1 Pc1 Front (proj1 Geo) After Bound Geo (fun z Pr G Time=>Fuel z Pr G ltac:(lia)) Query0 Journal Tables
Heads Light LaunchReady Regions Layout Clean)as(Packets & Buff & Writers & Motion & Steps).
assert(Every:forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(protected_chains input ctxt s0 k s (cut+1) bs pl rows n bo arr tx log buf msg fence first L
D At (proj1 Geo) After (fun B=>Entry ltac:(lia)) Packets Steps x Hist On T). }
assert(Storage:forall a,payment_origin L s a cut ->exists frames,
storage_head bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a (x & Pr & On & T & Same & Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _).
exists (cons (ev,rec) tail).
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Same
(Every x Hist On T ev rec tail (conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->history_relocations s (clock last-1)).
{ refine(inclusive_prefix_relocations input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L
D Map At Uc Pc Front (proj1 Geo) After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full & Stack & Own0 & Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
refine(conj Heads(conj Every(conj Storage _))).
exact(fun sel=>origin_cache_clear s cut bs pl rows n bo arr tx log buf msg fence first L sel M Storage Moves). }
assert(Build:forall cut,lower<=cut ->payment_meter_origin s cut L ->
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) s lower (cut+1) ->(prior_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) start s cut).
{ intros cut Le Fuel Dispatch.
destruct(Facts cut Le Fuel Dispatch)as(Heads & Every & Storage & Clear).
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage Clear x Hist On T). }
pose proof(writer_induction bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Supply Build)as Derive.
split;[exact(Derive lower (N.le_refl _) Fuel0)|].
refine(Facts lower (N.le_refl _) Fuel0 (Derive (lower+1) ltac:(lia) _)).
intros x Past On Time;exact(Fuel0 x Past On ltac:(lia)).
Qed.
End Driver.
End Qz3489.

Module Qz348a.
Import Qz340b.
Import Qz31de.
Import Qz340f.
Import Qz3410 Qz31d2.
Import Qz3059 Qz234c.
Import Qz31ef.
Import Qz31ee Qz8b8.
Import Qz31e5.
Import Qz31f2.
Import Qzed2.
Import Qz3411.
Import Qz2c05 Qz31f4.
Import Qz129f.
Import Qz3413 Qz3419 Qz21ab Qz10e4 Qz344e.
Import Qz31f8.
Import Qz345e.
Import Qz345d Qz345c Qz344f Qz3450.
Import Qz30c9.
Import Qz2c25.
Import Qz306c Qz3222.
Import Qz3461 Qz31b2.
Import Qz3460.
Import Qz345b.
Import Qz345a Qz3ab.
Import Qz3458.
Import Qz3457.
Import Qz3456.
Import Qz3454 Qz3455.
Import Qz3453.
Import Qz30bc Qz3462 Qz1700.
Import Qz3229.
Import Qz3226 Qz2c27.
Import Qz322a.
Import Qz322d.
Import Qz3463 Qz1051.
Import Qz2c29.
Import Qz2c1c.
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
Import SourceSemantics Parameters.
Import Qzd65 Qz182f Qz1f4f Qz1c3 Qz8b7 Qzf0c Qz3 Qz1 Qz1e6f Qz1393 Qz1898 Qz44f Qz1b4 Qz8b1 Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qzd78 Qz81 Qz22f1 Qz3220 Qz3407 Qz325f Qz3264 Qz234e Qz234d Qz2f9a Qz31b3 Qz2faa Qz2fac Qz2e2c Qz15bf Qz1dc1 Qz321 Qz3b4 Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz5ff Qz22e7.
Import Qz279c Qz304c Qz3408 Qz305c Qz305d Qzd62 Qz1631.
Import Qz2f9d Qze97.
Import Qz3068.
Import Qz33d4 Qz1b3.
Import Qz3466 Qz31dc Qz2c04 Qz4f.
Import Qz3399 Qz3396 Qz3397 Qz3398.
Import Qz114a Qzc08 Qz3076 Qz3075 Qz1765 Qz673.
Import Qz339b Qz3467.
Import Qz31db.
Import Qz3223.
Import Qz31bc.
Import Qz2349.
Import Qz346c Qz31d2 Qz306b.
Import Qz33d5 Qz31d1 Qz670 Qz325.
Import Qz33d7.
Import Qz346f Qz346e.
Import Qz3477.
Import Qz347f.
Import Qz3486.
Import Qz2c28 Qz3238 Qz31de Qz31d5.
Import Qz3263 Qzc0d Qz159.
Import Qz3225.
Import Qz2c3a Qz2c39 Qz3237 Qz2c05 Qz3259.
Import Qz328d Qz3265 Qz3061 Qz31f3 Qz3290 Qz3488.
Import Qz3291.
Import Qz3221 Qz1c09.
Import Qz2ac Qze3.
Import Qz23 Qz31b.
Import Qz31f0 Qz31f1 Qz2ffc Qz450 Qz189a Qz127b Qz54 Qz1b67 Qz248c Qz2489 Qz2ffa Qzf46 Qz2fc2 Qz2f78.
Import Qz26ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz8b7 Qzf0c Qz46c Qz1 Qz1e6f Qz464 Qz44f Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz15aa Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz55 Qz2fba Qz305f Qz2f9d Qz3061 Qz2467 Qz303c Qz30e4 Qz30ea Qz2faa Qz2fac Qz2e2c Qz15bf Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz8f2 Qz22e7.
Import Qz3193 Qz2f7a Qz316a.
Import Qz31b2.
Import Qz3060.
Import Qz31f2 Qz206a Qz2fc2 Qz2ffa Qz1b67 Qz2488 Qz2fb9 Qz133c Qz2ffc Qz248e Qz234d Qz2e2 Qz3be Qz1f4d Qz1377 Qz10 Qz248c Qz1375 Qz1374 Qz3b9 Qz1af9 Qzc Qz1b9 Qz1dc1.
Import Qz306b Qz30e8 Qz30e9 Qz3067 Qz1981 Qz2045 Qzf4a Qz81 Qzf3d.
Import Qz31b3 Qz3407 Qz234e Qz305d Qz305a Qz33d4 Qz3408 Qz3059 Qz304c Qz1631 Qz2f9a Qz2349 Qzd62 Qz46d Qz325 Qz31b9 Qz3d1.
Import Qz31da.
Import Qz3076 Qz31d5 Qz2c04 Qz31db Qz3068 Qz31de.
Import BBCopy Qz31b.
Import Qze3 Qz54 Qz2f01.
Import Qz31ee.
Import Qz31f3 Qz31d9 Qz31f0 Qz4f Qz23 Qz2097 Qz2092 Qz20f8 Qzf46 Qz2ac.
Import Qz3 Qze97 Qz3264 Qz3265 Qz3266 Qz3268 Qz3269 Qz326b Qz3270 Qz328d Qzd52.
Import Qz328e Qz328f Qz189a.
Import Qz234c.
Import Qz3290 Qz3489.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Head.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links x) /\driver_stack_placed x.

(* Every step obligation of a head, from facts at the head alone. The meter
   above the cut comes from the descending induction, so the message may
   still be in flight. *)
Theorem ordinary_live_writers input ctxt s0 k (head:state 64 HostMemory.HostMemory) high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start high ->saved_pair_words Qz1e.entry_call start high ->
payment_seeds start high ->code start=guest_table ->reached Qz1e.entry_call start driver head ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning head bs tx msg fence first owns ->receipt_root_query head msg owns ->
(root_structure (initial_frames head) ->target_stack head bs msg (initial_frames head)) ->
(forall child,active_child head child ->child_message_links head child msg) ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->balance_target_owned owns head ->
(high+1<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_meter_origin head high Live ->
input_nibble_order start pl ->under_output start driver head ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) reservation stop b len ->owns b len) ->
Live head ->covered_reads dir (w2n arr+128) (w2n tx) sel head ->cache_clear_of sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high ->
(prior_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high) /\
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high high) /\
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
high<clock b ->payment_origin Live head a high ->Live a ->forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->
(registered_heap ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links ep) ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns ep high) /\
history_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high.
Proof.
intros D start U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Entry HeadFuel
Nib Origin SubR Init Selected ClearHead Incl Sizes SupplyAt.
assert(M:mapped start)by exact(conj HeadCode(declaration_domain _ _ _ D)).
pose proof(proj1 Geo)as Before.
assert(After:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & A & B & C & _);lia).
assert(Arr:w2n arr+128<=w2n tx)by(destruct Geo as(_ & _ & _ & C & _);exact C).
assert(CatalogFloor:w2n arr+128<=floor)by(destruct Geo as(_ & _ & _ & _ & C);exact C).
assert(Balance:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(payment_balance_key_frame input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_heap input ctxt s0 k high Qz325.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
history_setter_cells).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_high input ctxt s0 k high Qz325.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:under_output start Qz325.finish_body en).
{ destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
exact(proj2(payment_code_publications input ctxt s0 k high Qz325.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity) LocalOrigin
(reached_trans _ _ _ _ _ _ Site Here) Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
(* The read proof works at any earlier cutoff. Its callbacks require
    the post-state to be strictly above that cutoff. This lets a writer
    consume the incoming directory bound without using its own result. *)
assert(ReadParts:forall cut,high<=cut ->payment_meter_origin head cut Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin Live head a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin Live head a (cut+1) ->cache_clear_of sel a) ->
(forall a,reached driver head frame_finish_select a ->creation_journal_names a log ->
payment_publications a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns frame_finish_select) /\
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel /\
history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:unpaired_releases_from Qz1e.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words Qz1e.entry_call start cut)
by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(raised_transaction_cut _ _ _ Uc Pc)as(Uplus & Pplus).
assert(Sc:payment_seeds start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
history_setter_cells).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head frame_finish_select a ->creation_journal_names a log ->
payment_publications a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns frame_finish_select).
{ intros a Here Names.
refine(payment_code_publications input ctxt s0 k cut frame_finish_select a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl (fun p len S=>proj2(Sizes p len S))
Every (ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
start head cut Site (proj1(proj2(proj2(proj2(proj2(Sc cut (N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->contained_word b len p ->
history_code_accounts Qz325.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qz325.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
b len p (Incl b len Pick) Cell0 L).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M (Qz450.declaration_base _ _ _ D) Site ltac:(lia) ltac:(lia) ltac:(lia) Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre & Past & On & Tick & Same & Hist).
destruct(Heads pre Hist On Tick)as((Bank & Keys) & _).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank
(payment_active_key bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:covered_reads dir (w2n arr+128) (w2n tx) owns a).
{ exact(covered_incl a dir (w2n arr+128) (w2n tx) sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut (N.le_refl _))as(_ & _ & _ & _ & _ & _ & Layout0 & Clean0).
refine(light_inputs_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind
_).
exact(timed_rows_at_cleanup bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm
(prepare_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a b ep cut stop sel OwnedReads ltac:(lia) Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords
(fun en z result child0 rec parent prev EntryE =>
history_replay_event bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev
OriginA LiveA Heads Every Epi Kind EntryE)
(creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites
(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S)))) Incl
Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind
(actual_child_path a ep Done Epi Kind) Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites (fun p len S=>proj1(proj2(Sizes p len S))) Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Incl Site Bound Geo Heads
(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo (N.le_trans _ _ _ Sponge Low) Query Empty Heads
(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub (proj1 M) Fuel (proj1(proj2(proj2(proj2(proj2(Sc cut (N.le_refl _))))))) Heads Incl (fun p len S=>proj2(Sizes p len S)) Stored (ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Uc Pc Site (N.le_trans _ _ _ Sponge PL) CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
exact(conj PublishSites(conj LocalFinish Reads)). }

assert(ReadAt:forall cut,high<=cut ->payment_meter_origin head cut Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin Live head a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin Live head a cut ->cache_clear_of sel a) ->
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel /\
forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
covered_reads dir (w2n arr+128) (w2n tx) sel x).
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache.
destruct(ReadParts cut Le Fuel0 Heads0 Every Stored
(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a (previous_payment_origin _ _ _ _ O)))as(_ & Finish & Reads).
split;[exact Finish|].
intros x Hist On T.
exact(history_live_limit Live head dir (w2n tx) cut (w2n arr+128) sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads) x Hist On ltac:(lia)). }
pose proof(inflight_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Balance Entry HeadFuel)as Build.
destruct Build as(Dispatch & Heads & Every & Stored & ClearCache);[|exact SupplyAt|].
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T.
destruct(ReadAt cut Le Fuel0 Heads0 Every Stored ClearCache)as(_ & Reads).
pose proof(Reads x Hist On T)as Read.
split;[exact(covered_incl x dir (w2n arr+128) (w2n tx) sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(history_linked _ _ _ Hist)(conj On(conj T(conj eq_refl Hist)))))). }
destruct(ReadAt high (N.le_refl _) HeadFuel Heads Every Stored ClearCache)as(LocalFinish & Reads).
split.
{ intros x H O T;refine(conj(Heads x H O T)(conj(Every x H O T)_)).
pose proof(Reads x H O T)as Read.
split;[exact(covered_incl x dir (w2n arr+128) (w2n tx) sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(history_linked _ _ _ H)(conj O(conj T(conj eq_refl H)))))). }
split;[exact Dispatch|split].
- intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
refine(proj2(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre & Past & On & Tick & Same & Hist).
exact(covered_same _ _ _ _ pre a Same (Reads pre Hist On Tick)).
- intros a b AtFinish Done E Cost (pre & Prefix & On & Time & Frame & Past) _ ep Epi TimeEp frames Storage.
exact(history_limit_same pre a dir _ Frame (covered_limit _ _ _ _ _ (Reads pre Past On Time))).
Qed.
End Head.
End Qz348a.

Module Qz348b.
Import Qz305c Qz3076 Qz31db Qz31de Qz3068.
Import Qz332b.
Import Qzd62 Qzd65.
Import Qz332c Qz3290 Qz2f01.
Import Qz31ef.
Import Qz31ee.
Import Qz31e5.
Import Qz31f2.
Import Qz26ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz1f4d Qz8b7 Qzf0c Qz46c Qz46d Qz1 Qz1e6f Qz464 Qz44f Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz15aa Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz55 Qz2fba Qz305f Qz305d Qz2f9d Qz234e Qz3059 Qz3061 Qz234d Qz2467 Qz2f9a Qz303c Qz30e4 Qz30ea Qz30e9 Qz2faa Qz2fac Qz2e2c Qz15bf Qz1dc1 Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz22e7.
Import Qz3193 Qz2f7a Qz316a.
Import Qz206a Qz31b2.
Import Qz31b3 Qz306b Qz3060.
Import Qz31f3 Qz31d9 Qz31f0 Qz4f Qz23 Qz2097 Qz2092 Qz20f8 Qzf46 Qz2ac.
Import Qz3 Qze97 Qz3264 Qz3265 Qz3266 Qz3268 Qz3269 Qz326b Qz3270 Qz328d Qzd52.
Import Qz328e Qz328f Qz189a.
Import Qz234c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3405 Qz33a8 Qz3305 Qz3290.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3409 Qz348a Qz3406 Qz33a5 Qz33a1 Qz33a2 Qz304c Qz1631.
Section Head.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links x) /\driver_stack_placed x.

Theorem ordinary_live_entry input ctxt s0 k (head:state 64 HostMemory.HostMemory) high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start high ->saved_pair_words Qz1e.entry_call start high ->
payment_seeds start high ->code start=guest_table ->reached Qz1e.entry_call start driver head ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning head bs tx msg fence first owns ->receipt_root_query head msg owns ->
(root_structure (initial_frames head) ->target_stack head bs msg (initial_frames head)) ->
(forall child,active_child head child ->child_message_links head child msg) ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->balance_target_owned owns head ->
(protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_meter_origin head high Live ->
input_nibble_order start pl ->under_output start driver head ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) reservation stop b len ->owns b len) ->
Live head ->covered_reads dir (w2n arr+128) (w2n tx) sel head ->cache_clear_of sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->high<clock x ->
forall Inv,ordinary_storage_entry start head x bs pl rows n bo arr tx log buf dir msg fence first owns Inv.
Proof.
intros D start U P Seeds Cstart At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes last Prefix On Tick Inv.
assert(Uy:unpaired_releases_from Qz1e.entry_call start(high))
by(intros p0 s1 f args b ls sh A B C E T G;exact(U p0 s1 f args b ls sh A B C E ltac:(lia)G)).
assert(Py:saved_pair_words Qz1e.entry_call start(high))
by(intros tag s1 sc fr A T B C;exact(P tag s1 sc fr A ltac:(lia)B C)).
assert(Balance:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns head(high)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(payment_balance_key_frame input ctxt s0 k(high)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a u op D Uy Py H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _ (conj Code(declaration_domain _ _ _ D):mapped start) At)as Mapped0.
assert(Handlers:writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)).
{ refine(history_handler_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)Mapped0
(history_tstore_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D
(conj Code(declaration_domain _ _ _ D)) At eq_refl SubR H17 H8 H9
(history_log_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)D
(conj Code(declaration_domain _ _ _ D)) At Uy Py
(history_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D
Under Uy Py Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(ordinary_live_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head(high)
D Uy Py (fun h B=>Seeds h ltac:(lia)) Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 (fun _=>H19)
Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior & Dispatch & Inputs & Restore).
(* The heap is needed only strictly above the popping step, so the finish
    steps used for it all end strictly above this cut. *)
destruct(raised_transaction_cut _ _ _ Uy Py)as(Uz & Pz).
assert(Keep:forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->high+1<=clock x ->
live_history Live head x /\ (registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) /\caller_table_links x) /\driver_stack_placed x).
{ intros x0 Px Ox Tx.
refine((ordinary_inflight_live bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns input ctxt s0 k head(high+1)
D Uz Pz (fun h B=>Seeds h ltac:(lia)) Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _ (fun _=>H19)
_ _ Nib Under SubR Init _ _ x0 Px Ox Tx)).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(previous_payment_origin _ _ _ _ O)
Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(previous_payment_origin _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr & St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(previous_payment_origin _ _ _ _ O)La ep Epi ltac:(lia)). }
destruct(Keep last Prefix On ltac:(lia))as(H & L).
destruct(Prior last H On ltac:(lia))as((Bank & Pack & Target & Journal) & Store & _ & Read).
exact(conj(conj Bank(conj Pack(conj Target(fun Pr _=>Journal Pr L))))(conj Store(conj H11 Read))).
Qed.
End Head.
End Qz348b.

Module Qz348c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qz142c Qzb04 Qzd4 Qz1 Qz784 Qz19d2 Qze0 Qz13a3 Qzd66 Qzf7 Qzf0d Qz5 Qz161d Qz233a Qz2d97.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)

Import alignment.
Local Example sender_after_environment:
spine_slot mark_msg (strlit "sender") environment_allocation=true /\
spine_slot process_message_binding (strlit "sender") msg_node=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma sender_local_at_invoke {F}(m e site:state 64 F):
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(split_caller_path mark_msg process_message_binding _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a & ToA & After).
destruct(split_caller_path environment_mark mark_msg _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0 & Env & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(spine_slot_sound _ _ _ _ _ _ After(proj2 sender_after_environment))
(spine_slot_sound _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.

Definition sender_reservation {F}(site:state 64 F):=
exists bs tx msg fence first key,
FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
has_word site(strlit "m")msg /\has_word site(strlit "sender")key /\
gas_cell site msg 16=Word key /\reserved_address_key site bs tx msg fence first key.

Lemma reserve_sender_at_invoke {F}(site:state 64 F)bs tx msg fence first key owns:
message_tables_owning site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->
has_word site(strlit "m")msg ->has_word site(strlit "sender")key ->
gas_cell site msg 16=Word key ->sender_reservation site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(seed_owned_runtime_tables site bs tx msg fence first owns Tables) Region).
Qed.
End Qz348c.

Module Qz348d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qz1750 Qzcb8 Qz1623 Qzb04 Qz2d94 Qzd4 Qz1 Qz1dd6 Qz1393 Qz1767 Qz450 Qz784 Qz1655 Qz19d2 Qz44f Qz4a Qz23 Qz31b Qz1638 Qze0 Qz18 Qz2d9b Qz2dad Qz1e07 Qz1656 Qz1626 Qz2db0 Qz5d5 Qz13a3 Qze1 Qz8c7 Qz81 Qz1652 Qzf7 Qze3 Qz5 Qz1dfa Qz1def Qz1e Qz159 Qz173 Qz1615 Qz2dae Qz1345 Qz1e06 Qz2d99 Qz2d97 Qz2d96 Qz1fe3 Qz2d95 Qz4f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)

Import alignment.
Import Qz22e7 Qz31fa.
Definition sender_aligned_at {F}(sc:state 64 F):Prop:=
forall msg key,has_word sc(strlit "m")msg ->gas_cell sc msg 16=Word key ->aligned 3 key.

Import Qz348c.
Definition sender_at_invocation (start site:state 64 HostMemory.HostMemory)lower:=
sender_aligned_at site /\
exists e,reached Qz1e.entry_call start environment_allocation e /\
reached environment_allocation e invoke_message site /\lower<=clock e /\
(caller_table_links e ->caller_table_links site) /\
sender_reservation site /\
exists pre m first bs pl rows n bo arr ws cells,
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells.

Theorem ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall pre m site,reached Qz1e.entry_call start tx_body pre ->inv pre ->
gas_cell pre bo 24=gas_cell first bo 24 /\block_receipt_rows pre bs bo arr ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
lower<=clock site ->
inv m ->ordinary_fresh_tables bo arr pl rows n bs cells m ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\
inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\
lower<=clock e /\warming_state_frame e site /\gas_cell site bo 24=gas_cell e bo 24 /\
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(environment_protects_interval e bs pl rows n bo arr protected /\environment_recipient_seed e /\environment_input_recipient e bs) ->
creation_count_source e lower ->forall c,cells c ->sender_at_invocation start site lower).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_payload_digits input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P Cut Beacon)as(other & hdr & block & count & _ & Nib & Sponge & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached Qz1e.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub & rcs & receipt_count & _ & _ & _ & Order & Before & RcEnd & _).
destruct ReceiptPre as(PtrPre & SepPre).
pose proof Cells as(c & C);pose proof Initial as(_ & Cats).
assert(Fsite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start pre m lower bs pl rows n bo arr c M (declaration_base _ _ _ D) U P
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fsite Fresh(Cats c C) SepPre)as(Keep & Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply frame_slot_offset;pose proof(proj1 Initial)as(hp & buf & bs0 & tab & _ & _ & _ & Bound & _);pose proof(w2n_lt arr);lia. }
set(watch:=fun (e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n sponge_frontier<=w2n x /\forall h,heap_ptr_at e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\forall protect,sender_protected_pair u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out & p & q & tx & log & buf & dir & floor & key & _ & _ & _ & Tail & Align & _ & Sq & _ & _ & _ & Present & Layout & SB & Lower).
assert(Se:has_word e(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
destruct(sender_at_creation start e a u bs pl rows n bo arr tx log buf key mv _ M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) ToA R Bound Send MemKeep Layout (or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia) Se Present)as(Named & Hit).
exists key;split;[exact Named|intro protect;exact(present_sender_pair u tx key _ Hit)]. }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\lower<=clock e /\
inv e /\warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & ToE & TimeE & Ie & Data & AtMessage & Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_ & _ & PlEnd & _) & _);lia|].
intros h H;pose proof(proj2 Ie c C)as(_ & _ & (eh & log & buf & items & r & He & _ & _ & _ & BL & BH & _) & _).
unfold heap_ptr_at in H,He;rewrite H in He;injection He as <-.
pose proof(proj1 Ie)as(h0 & kb & bs0 & tab0 & _ & _ & _ & Bound & _);lia.
- assert(Older:forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as <-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(warming_block_rows e site bs pl rows n bo arr c prop (proj2 Ie c C) _ Data Older R0).
pose proof Catalog as((_ & _ & EndPl & _) & _);lia. }
intros protected LoProtected HiProtected (GapE & RecipientSeed & InBlock) Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(tx & log & buf & dir & floor & key & storage & J & B & _ & BufLo & EndB & Floor & _ & SenderQuery & StorageLo & L & Scan & Empty & SenderE & _).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached tx_body pre invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(path_code _ _ (proj1 M) _ _ At)as PreCode.
pose proof Data as((fence & h & Fence & Limit) & _);pose proof(proj1 L)as Group.
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof Catalog as((_ & _ & PlEnd & _) & _);lia).
destruct(AtMessage fence Fence RecipientSeed)as(msg & first_table & Named & WarmTables & Value & Origin).
pose proof Data as(_ & _ & Dom & Byte & Globals).
destruct(warmed_admission_sender e site bs pl rows n bo arr tx log buf msg fence first_table _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In decoder_catalog_globals];tauto)
ltac:(apply Globals;left;reflexivity) ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell & Query & Owned).

destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(out & p & q & tx0 & log0 & buf0 & dir0 & floor0 & key0 & _ & _ & _ & Tail & Align & _ & Sq & _).
assert(Se:has_word e(strlit "sender")key0)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold has_word in SenderE,Se;rewrite SenderE in Se;now injection Se as <-. }
assert(Reserve:sender_reservation site).
{ refine(reserve_sender_at_invoke site bs tx msg fence first_table key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold has_word;rewrite(sender_local_at_invoke m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed
(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(warmed_caller_links e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold has_word in Nm,Named.
rewrite Named in Nm;injection Nm as <-.
rewrite SenderCell in Cell;now injection Cell as <-. }
assert(InvE:forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\ lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & E & T & KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H)) M (declaration_base _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia) Path Cells Sponge ltac:(lia) _ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_ & _ & PlBs & _) & _).
intros row tab Member RowSlot;pose proof(catalog_table_header_floor e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA & RowsA) & Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(warming_recipient_from_environment start e a sn s1 mv tab M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key & Named & Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qz348d.

Module Qz348e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import words.
Import asm.
Import alignment.

Import Qzcb8 Qz1c2 Qz1623 Qz1 Qz1393 Qz450 Qz784 Qz1655 Qz19d2 Qz44f Qz2dfb Qz348d Qz23 Qz31b Qz281d Qz174a Qz2df0 Qze0 Qz18 Qz2d9b Qz1768 Qz5d5 Qz13a3 Qz8c7 Qz81 Qz1652 Qzf7 Qz5 Qz1e Qz8f2 Qz159 Qz173 Qz1615 Qz1e06 Qz2d97 Qz2d96 Qz1fe3 Qz4f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* guarded_sender_site with the environment seeds discharged. *)

Theorem guarded_sender_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
(forall pre mid e,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower) ->
forall sc,reached Qz1e.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem guarded_sender_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall sc,reached Qz1e.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_sender_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End Qz348e.

Module Qz348f.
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
Import Qz1c6 Qz2510 Qz2cfc Qz2cef Qz2ab0 Qzcc1 Qz2e61 Qzcb8 Qz2329 Qz1c2 Qz3 Qz17c Qzcc3 Qz450 Qz2e60 Qz232d Qz1776 Qz176a Qz1655 Qz2e00 Qz44f Qz176e Qz348d Qz348e Qz23 Qz31b Qz1617 Qzcc2 Qz6ad Qzcca Qz281d Qz2e62 Qz18 Qz2e63 Qz1768 Qz2ac Qz5d5 Qze1 Qz81 Qz1050 Qz1652 Qzf7 Qze3 Qz5 Qz1e Qz8f2 Qz6ac Qz2e5f Qz2e91 Qz2e92 Qz176f Qz173 Qz1941 Qz1615 Qz1400.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition invocation_sender_alignment(start:state 64 HostMemory.HostMemory)lower:=
forall sc,reached Qz1e.entry_call start invoke_message sc ->lower<=clock sc ->sender_at_invocation start sc lower.
Theorem sender_for62 input ctxt s0 k lower (eligible:word 64->Prop):
(forall cell,w2n sponge_frontier<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
timed_package_for62 eligible start(lower+1) ->invocation_sender_alignment start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(timed_beacon_system_at_invoke2 input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(initialized_receipt_catalog_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(first_encoded_descriptor_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(beacon_initial_block_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(first_receipt_vector_geometry input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(beacon_block_receipt_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Gb:guarded_transaction_state b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(catalog_request_output_value b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low (Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(block_entry_word start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(reached_keeps_key _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(block_key_address bs)+52<=w2n bo).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(block_key_address bs)+52<=w2n(be+n2w 32)%w).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(beacon_call,b)=(None,bret) ->lower+1<=clock bret ->
(guarded_transaction_state b bo arr pl rows n bs ws b /\block_environment_rows b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws bret /\block_environment_rows bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(system_call_step5 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(reached_trans _ _ _ _ _ _ Rb CallAt)(path_code _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(path_code _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower+1<=clock hret ->
(guarded_transaction_state b bo arr pl rows n bs ws h /\block_environment_rows h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws hret /\block_environment_rows hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(system_call_step5 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(path_code _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->lower+1<=clock init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(joint_prefix_actual input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(initial_environment_rows b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R)))).
assert(InitC:forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo)
by(intros init R;pose proof(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:kloop_word start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(unique_beacon_call_state start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached Qz1e.entry_call start tx_body x ->lower+1<=clock x ->
guarded_transaction_state b bo arr pl rows n bs ws x /\block_environment_rows x bs bo).
{ intros x Rx Tx.
exact(guarded_transaction_environment_rows start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->guarded_transaction_state b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:returning_environment_word start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia) Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached Qz1e.entry_call start tx_body pre ->lower+1+1<=clock pre ->
transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)pre ->block_environment_rows pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(guarded_warm_k input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(guarded_sender_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem sender_of_residuals64 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
timed_package_residuals64 start(lower+1) ->invocation_sender_alignment start(lower+1).
Proof.
intros D start U P Res.
refine(sender_for62 input ctxt s0 k lower (fun ws=>w2n sponge_frontier<=w2n ws)
(fun _ H=>H) D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(beacon_env_room input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(beacon_join_from_storage input ctxt s0 k b sys z (lower+1) bs pl rows n bo arr ws (be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qz348f.

Module Qz3490.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qz18 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.

Import Qz55 Qz1 Qz2ac Qz3b4 Qz328 Qz896 Qz3ba Qz3b7 Qzf7 Qz2ea Qz3b8 Qz8b7 Qzf69 Qz8c Qz1d3 Qz8f Qz133c Qzf26 Qzf21 Qze93 Qz331e Qz3dc Qz3e2 Qz890.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz3490.

Module Qz3491.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qz18 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.

Import Qz55 Qz1 Qz2ac Qz3b4 Qz328 Qz896 Qz3ba Qz3b7 Qzf7 Qz2ea Qz3b8 Qz8b7 Qz331f Qz3490 Qzf69 Qz8c Qz1d3 Qz8f Qz133c Qzf26 Qzf21 Qze93 Qz331e Qz3dc Qz3e2 Qz890.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz3491.

Module Qz3492.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz23e7 Qze68 Qz60d Qz197f Qz18bd Qz1b5b Qz8b3 Qz172f Qze1 Qz150a Qz123e Qze89 Qz1218 Qz479.
Import Qz331d Qzf26 Qz331f Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3352 Qze93 Qze6f Qz2c2.
Theorem startup_move_stack {F}(en x t:state 64 F) ev rec site args body ls rt r:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->transfer_call_frame en cell) ->
reached prologue en site x ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
startup_stack x ev rec ->startup_stack t ev rec.
Proof.
intros M Fr Gap Cells At Here Enter Run Flow (Ev & R & (w & E) & base & sp & cap & fp & top & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x t (strlit "move_ether") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Fn:body=function_body guestFn_move_ether)by(rewrite(Qz1218.entry_body x _ _ _ _ _ (proj1 Mx) Enter);reflexivity).
subst body.
pose proof(move_start_keys (set_locals ls(dec_clock x)) t _ (proj1 Mx) Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Fields:forall i,i<=232 ->gas_cell t ev i=gas_cell x ev i).
{ intros i H;unfold gas_cell;refine(Cells _ _ site x args _ ls rt At Here Enter _ t Run Flow).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold active_child in Ev;unfold startup_stack,active_child,empty_word,placed_stack.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
4:exact(move_start_scratch(set_locals ls(dec_clock x)) t top rv Mx Top Run).
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End Qz3492.

Module Qz3493.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz23e7 Qze68 Qz60d Qz197f Qz18bd Qz1b5b Qz8b3 Qz172f Qze1 Qz150a Qz123e Qze89 Qz1218 Qz479.
Import Qz331d Qzf26 Qz331f Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3352 Qze93 Qze6f Qz2c2.

Import Qz3492 Qzf21 Qze97 Qzef6 Qzf0c Qz6f5 Qz670 Qzeed.
Section Move.
Context {F:Type} (en:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition startup_move_regions:=forall site args x ls rt rv y,
calls_here site(strlit "move_ether")args ->reached prologue en site x ->
Qz81.entry_call x(strlit "move_ether")args(function_body guestFn_move_ether)ls rt ->
evaluate(function_body guestFn_move_ether,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\
(forall i,i=152 \/i=160 ->gas_cell y msg i=gas_cell x msg i) /\
forall base len addr,(instance_segments a base len \/instance_segments b base len) ->
contained_word base len addr ->memory y addr=memory x addr.

Theorem linked_move_regions:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->transfer_call_frame en cell) ->
startup_move_regions ->linked_prologue_writer en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "move_ether").
Proof.
intros M Fr Gap Cells Regions site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x y (strlit "move_ether") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Fn:body=function_body guestFn_move_ether)by(rewrite(Qz1218.entry_body x _ _ _ _ _ (proj1 Mx) Enter);reflexivity).
subst body.
destruct(Regions site args x ls rt rv y Here At Enter Run Time Live)as(Tables & Handles & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Live as(Stack & _ & (floor & Pa & Pb & Wa & Wb & Ra & Rb & Apart) & Links).
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(C:forall i,i=168 \/i=176 ->load_table(memory y)ev i=load_table(memory x)ev i).
{ intros i H;unfold load_table;f_equal;refine(Cells _ _ site x args _ ls rt At Here Enter _ y Run Flow).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(H:forall i,i=152 \/i=160 ->load_table(memory y)msg i=load_table(memory x)msg i).
{ intros i I;unfold load_table;f_equal;exact(Handles i I). }
split;[exact(startup_move_stack en x y ev rec site args _ ls rt _ M Fr Gap Cells At Here Enter Run Flow Stack)|].
refine(conj Tables(conj _ _)).
- exists floor;unfold child_access_rows;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+ exact(truncate_row_segments x y floor a Ra Dom Byte (fun p n c S=>Keep p n c(or_introl S))).
+ exact(truncate_row_segments x y floor b Rb Dom Byte (fun p n c S=>Keep p n c(or_intror S))).
- unfold child_message_links;rewrite !C,!H by auto;exact Links.
Qed.
End Move.
End Qz3493.

Module Qz3494.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qz18 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.

Import Qz55 Qz1 Qz2ac Qz3b4 Qz328 Qz896 Qz3ba Qz3b7 Qzf7 Qz2ea Qz3b8 Qz8b7 Qz331f Qz3490 Qzf69 Qz8c Qz1d3 Qz8f Qz133c Qzf26 Qzf21 Qze93 Qz331e Qz3dc Qz3e2 Qz890.
Import List.
Import ListNotations.
Import Qz3491 Qz18b3 Qz1fe6 Qz1f3e Qz1ecd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz3494.

Module Qz3495.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qz18 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.

Import Qz55 Qz1 Qz2ac Qz3b4 Qz328 Qz896 Qz3ba Qz3b7 Qzf7 Qz2ea Qz3b8 Qz8b7 Qz331f Qz3490 Qzf69 Qz8c Qz1d3 Qz8f Qz133c Qzf26 Qzf21 Qze93 Qz331e Qz3dc Qz3e2 Qz890.
Import List.
Import ListNotations.
Import Qz3491 Qz18b3 Qz1fe6 Qz1f3e Qz1ecd.
Import Qz3493 Qz3494.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz3495.

Module Qz3496.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qze99 Qze97 Qz5 Qz670 Qzc08 Qz159 Qzd60 Qz8c5 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.

Import Qz6a5 Qz261e Qzef6 Qzf0c Qzed2 Qz6f5 Qzde Qz4a Qzd4.
Import List.
Import ListNotations.
Lemma runtime_cells_warm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
(forall hp,heap_ptr_at s hp ->runtime_cells s t bs tx msg hp owns) ->
forall base len addr,(instance_segments a base len \/instance_segments b base len) ->
contained_word base len addr ->memory t addr=memory s addr.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.
intros Cells.
pose proof(proj2(Cells hp H)old fresh warm Block Tx Warm Group)as Keep.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(reusable_address_unique s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor hp b storage(proj1 Rb)Bready Pb)).

rewrite Aeq,Beq;intros base len addr [Seg|Seg] Word.
- exact(Keep account base len addr Ia Seg Word).
- exact(Keep storage base len addr Ib Seg Word).
Qed.
End Qz3496.

Module Qz3497.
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
Import alignment.
Import Qz459 Qz458 Qz3 Qz32d Qz2df Qz1218 Qz450 Qz318 Qz456 Qz23 Qz31b Qz473 Qz206d Qz18 Qz5d5 Qz5f7 Qz454 Qz1956 Qze1 Qz31e Qz81 Qz5 Qz1e Qz44d Qz159 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition pre_watch(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")
|_=>false end.
Example pre_watch_checks:
forallb(excluded_entry pre_watch arena_family)(functions guestAst)=true /\
forallb(excluded_entry pre_watch init_only)(functions guestAst)=true /\
excludes_site pre_watch init_only first_initializer=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma pre_safe:directly_safe(function_body guestFn_run_precompile).
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma pre_complete:complete_pairs(function_body guestFn_run_precompile)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem pre_frontier input ctxt s0 k lower site x args body ls rt r y hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start site x ->calls_here site(strlit "run_precompile")args ->
Qz81.entry_call x(strlit "run_precompile")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->
exists top,heap_ptr_at y top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros D start U P At Here Entry Run Flow Time Ptr Lim.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(prologue_writer_heap_floor x y _ args body ls rt r (w2n hp) C (or_intror(or_introl eq_refl)) Entry
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & Stop & Span).
assert(Fn:body=function_body guestFn_run_precompile)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Entry);reflexivity).
subst body.
assert(Edge:child_run site x (function_body guestFn_run_precompile)(set_locals ls(dec_clock x))).
{
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Entry. }
destruct pre_watch_checks as(C1 & C2 & C3).
assert(Ar:guest_arenas x).
{ refine(paired_source_arena pre_watch start x site lower C1 C2 eq_refl eq_refl C3 _ _ M (declaration_base _ _ _ D) U P _ At _).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (evaluate_clock _ _ _ _ Run)(child_clock_bound _ _ _ _ Edge))). }
destruct(arenas_after input ctxt s0 k lower _ y _ r D U P (reached_child _ _ _ _ _ _ At Edge) pre_safe pre_complete Run Flow Time
ltac:(destruct Ar as(h & f & sp & T);exists h,f,sp;exact T))as(h & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Ah & _).
rewrite Stop in Hh;injection Hh as <-;exists top;auto.
Qed.
End Qz3497.

Module Qz3498.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd4 Qz17c Qz1218 Qz4a Qz2c2 Qzde Qz8b1 Qz1971 Qz473 Qz197a Qze6f Qz616 Qze93 Qz31e Qz81 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import ListNotations.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Definition pre_keys:=List.map strlit ["ev";"cur_cont";"frame_mem_ptr";"evm_empty";"scratch_ptr";"bs";"ts"].
Definition pre_list:=List.map strlit ["add_sat";
"alloc";
"be_top_bit";
"bit_length64";
"blake2_g";
"blake2b_f";
"bls_fp_add";
"bls_fp_add_raw";
"bls_fp_decode64";
"bls_fp_encode64";
"bls_fp_eq";
"bls_fp_from_be48";
"bls_fp_from_mont";
"bls_fp_half_can";
"bls_fp_inv";
"bls_fp_inv_raw";
"bls_fp_is_high";
"bls_fp_is_zero";
"bls_fp_lt_raw";
"bls_fp_mul";
"bls_fp_neg";
"bls_fp_pow";
"bls_fp_sgn0";
"bls_fp_shr1";
"bls_fp_sqr";
"bls_fp_sub";
"bls_fp_sub_raw";
"bls_fp_to_be48";
"bls_fp_to_mont";
"bls_g1_add_exec";
"bls_g1_msm_discount";
"bls_g1_msm_exec";
"bls_g2_add_exec";
"bls_g2_msm_discount";
"bls_g2_msm_exec";
"bls_map_fp2_to_g2_exec";
"bls_map_fp_to_g1_exec";
"bls_pairing_exec";
"bn254_g1_add";
"bn254_g1_mul";
"bn254_g1_to_bytes";
"bn254_init";
"bn254_miller_raw";
"bn254_pairing_check";
"bn254_parse_g1";
"bn254_parse_g2";
"bn_divmnu";
"bn_from_be";
"bn_mod";
"bn_mul";
"bn_to_be";
"bswap64";
"buffer_read";
"ceil32";
"charge_gas";
"digits_divmod";
"digits_len";
"digits_to_u256";
"div64by32";
"divmnu";
"ec_add_affine";
"ec_double";
"ec_is_infinity";
"ec_mul2";
"ec_set_affine";
"ec_set_infinity";
"ec_to_affine";
"ecp_add";
"ecp_double";
"ecp_is_inf";
"ecp_linefunc";
"ecp_mul";
"ecp_set_inf";
"fe_add";
"fe_eq";
"fe_is_zero";
"fe_mul";
"fe_mul_small";
"fe_neg";
"fe_set_one";
"fe_set_zero";
"fe_sqr";
"fe_sub";
"fn_inv";
"fn_mul";
"fp12_conj";
"fp12_copy";
"fp12_exp_x";
"fp12_final_exp";
"fp12_frob";
"fp12_inv";
"fp12_is_one";
"fp12_mul";
"fp12_pow_absx";
"fp12_set_one";
"fp2_add";
"fp2_conj";
"fp2_copy";
"fp2_eq";
"fp2_inv";
"fp2_is_zero";
"fp2_mul";
"fp2_mul_xi";
"fp2_neg";
"fp2_pow";
"fp2_scale";
"fp2_set_one";
"fp2_set_zero";
"fp2_sgn0";
"fp2_sqr";
"fp2_sub";
"fp6_add";
"fp6_copy";
"fp6_inv";
"fp6_mul";
"fp6_mul_v";
"fp6_neg";
"fp6_set_one";
"fp6_set_zero";
"fp6_sub";
"fp_add";
"fp_inv";
"fp_mul";
"fp_neg";
"fp_pow";
"fp_reduce";
"fp_sqr";
"fp_sqrt";
"fp_sub";
"fq12_cast";
"fq12_frob";
"fq12_inv";
"fq12_mul";
"fq12_pow_words";
"fq12_reduce";
"fq12_sqr";
"fq12_twist";
"fq2_mul";
"fq_add";
"fq_from_mont";
"fq_inv";
"fq_mul";
"fq_mul_small";
"fq_neg";
"fq_poly_deg";
"fq_poly_submul";
"fq_sub";
"fq_to_mont";
"g1_add";
"g1_copy";
"g1_decode";
"g1_double";
"g1_encode";
"g1_is_inf";
"g1_mul";
"g1_normalize";
"g1_on_curve";
"g1_set_inf";
"g1_subgroup_check";
"g2_add";
"g2_copy";
"g2_decode";
"g2_double";
"g2_encode";
"g2_is_inf";
"g2_mul";
"g2_neg";
"g2_normalize";
"g2_on_curve";
"g2_set_inf";
"g2_subgroup_check";
"heap_mark";
"heap_release";
"is_zero_bytes";
"iso_horner_fp";
"iso_horner_fp2";
"iso_map_g1";
"iso_map_g2";
"keccak256";
"keccak_absorb_block";
"keccak_f1600";
"kzg_decompress_g1";
"kzg_load_g1";
"kzg_neg_scalar";
"kzg_point_evaluation_exec";
"kzg_verify";
"map_fp2_to_g2";
"map_fp_to_g1";
"max";
"memcpy";
"memeq";
"memzero";
"min";
"mod_half";
"mod_sub";
"modexp";
"modexp_gas";
"modinv_bin";
"mul64x64";
"nlz32";
"p256_ec_add_affine";
"p256_ec_double";
"p256_ec_mul2";
"p256_fp_add";
"p256_fp_mul";
"p256_fp_reduce";
"p256_fp_sqr";
"p256_fp_sub";
"p256_on_curve";
"p256_set_affine";
"p256_set_infinity";
"p256_verify";
"pair_accumulate";
"pair_addition_step";
"pair_doubling_step";
"pair_ell";
"pair_miller_loop";
"pre_alt_bn128_add";
"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";
"pre_blake2f";
"pre_bls_g1_add";
"pre_bls_g1_msm";
"pre_bls_g2_add";
"pre_bls_g2_msm";
"pre_bls_map_fp2_to_g2";
"pre_bls_map_fp_to_g1";
"pre_bls_pairing";
"pre_ecrecover";
"pre_identity";
"pre_kzg_point_evaluation";
"pre_modexp";
"pre_p256verify";
"pre_ripemd160";
"pre_sha256";
"ripemd160";
"ripemd160_block";
"rmd_f";
"rmd_k";
"rmd_kp";
"run_precompile";
"sat_word";
"secp256k1_address_of_point";
"secp256k1_decompress_r";
"secp256k1_ecrecover";
"secp256k1_recover";
"sha256";
"sha256_block";
"sha256_finish";
"sha256_state_init";
"st_be32";
"st_be64";
"st_le32";
"st_le64";
"swu_g1";
"swu_g2";
"swu_sqrt_division_fp";
"swu_sqrt_division_fp2";
"trap_with";
"u256_add";
"u256_add_carry";
"u256_bit";
"u256_bit_length";
"u256_divmod";
"u256_eq";
"u256_fits_word";
"u256_from_be";
"u256_is_zero";
"u256_limb";
"u256_lt";
"u256_mod";
"u256_mul_full";
"u256_mulmod";
"u256_sub";
"u256_to_be32";
"u256_to_digits";
"udivmod";
"words_of"].

Import Ascii.
Fixpoint pre_eq (x y:list ascii):bool:=
match x,y with
|[],[]=>true
|h::xs,k::ys=>if Ascii.eqb h k then pre_eq xs ys else false
|_,_=>false end.
Definition pre_names(f:mlstring):=existsb(fun g=>pre_eq(explode f)(explode g))pre_list.
Lemma pre_closed:forallb(fun key=>forallb(entry_ok key pre_names)(functions guestAst) &&
keeps_key key pre_names(precompile_dispatch))pre_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pre_start_keys {F}(s t:state 64 F)r:
code s=guest_table ->evaluate(precompile_dispatch,s)=(r,t) ->
forall key,List.In key pre_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)pre_closed key K)as H;apply andb_true_iff in H as(A & B).
exact(run_keeps_key key pre_names A (precompile_dispatch,s) C B r t Run).
Qed.

Local Opaque guestAst guest_table evaluate.
Theorem startup_precompile_stack input ctxt s0 k site x child rec args b ls rt outcome y:
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
code x=guest_table ->reached Qz1e.entry_call (set_clock k s0) site x ->
calls_here site (strlit "run_precompile") args ->
Qz81.entry_call x (strlit "run_precompile") args b ls rt ->
startup_stack x child rec -> frame_record child ->
evaluate (b,set_locals ls (dec_clock x))=(outcome,y) -> finish_or_error outcome ->
startup_stack y child rec.
Proof.
intros D Code At Call Entry (Active & Cur & (w & E) & base & sp & cap & fp & top & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest) Fr Run Flow.
assert (Body : b=precompile_dispatch).
{ rewrite (Qz1218.entry_body x _ _ _ _ _ Code Entry); reflexivity. }
subst b.
pose proof(pre_start_keys (set_locals ls(dec_clock x)) y outcome Code Run)as Keep.
assert(Fields:forall off,off=8 \/off=16 \/off=232 ->gas_cell y child off=gas_cell x child off).
{ intros off Off.
assert (Above : scratchStart<=w2n (child+n2w off)%w).
{ destruct Fr as (Bottom & Roof & _); change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by (change (dimword 64) with 18446744073709551616; lia); lia. }
exact(initialized_dispatch_keeps_observed_cell input ctxt s0 k site x args ls rt child (child+n2w off)%w
outcome y D At Call Entry Active Fr Above (or_intror (ex_intro _ off (conj (or_intror Off) eq_refl)))
(modexp_division_frame _ Above) Run Flow). }
unfold active_child in Active;unfold startup_stack,active_child,empty_word,placed_stack.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End Qz3498.

Module Qz3499.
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
Import Qzd65 Qz8b7 Qzef6 Qzf0c Qz1218 Qz4a Qzde Qz23 Qz473 Qz331f Qzf26 Qz18 Qz5d5 Qz616 Qz3dc Qze1 Qz31e Qz81 Qz6f5 Qze3 Qz3496 Qz261e Qz5 Qz670 Qzc08 Qz1e Qz3497 Qz1f53 Qz3498 Qz159 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Pre.
Context (en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition startup_pre_cells:=forall site args x ls rt r y hp,
calls_here site(strlit "run_precompile")args ->reached prologue en site x ->
Qz81.entry_call x(strlit "run_precompile")args precompile_dispatch ls rt ->
evaluate(precompile_dispatch,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->
lower<=clock y ->linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
heap_ptr_at x hp ->
runtime_cells x y bs tx msg hp (message_table_regions bs pl rows n bo arr tx log builder fence first).

Theorem linked_pre_regions input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->frame_record ev ->
startup_pre_cells ->linked_prologue_writer en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "run_precompile").
Proof.
intros D start U P Reach Fr Cells site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(reached_trans _ _ _ _ _ _ Reach At)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Rx)as Cx.
assert(Fn:body=precompile_dispatch)by(rewrite(Qz1218.entry_body x _ _ _ _ _ Cx Enter);reflexivity).
subst body.
pose proof Live as(Stack & Tables & (floor & Pa & Pb & Wa & Wb & Ra & Rb & Apart) & Links).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(Cells site args x ls rt r y hp Here At Enter Run Flow Time Live Ptr)as Frame.
pose proof(runtime_cells_warm x y bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables
(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Apart)))))) (proj1 Links)(proj2 Links)
(fun h H=>Cells site args x ls rt r y h Here At Enter Run Flow Time Live H))as Keep.
destruct(pre_frontier input ctxt s0 k lower site x args _ ls rt r y hp D U P Rx Here Enter Run Flow Time Ptr Lim)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(pre_start_keys (set_locals ls(dec_clock x)) y r Cx Run)as Keys.
assert(C:forall i,i=168 \/i=176 ->load_table(memory y)ev i=load_table(memory x)ev i).
{ intros i H;unfold load_table;f_equal;exact(reached_precompile_handle input ctxt s0 k site x ev args _ ls rt r y i D Rx Here Enter (proj1 Stack) Fr H Run Flow). }
assert(H:forall i,i=152 \/i=160 ->load_table(memory y)msg i=load_table(memory x)msg i).
{ intros i I;unfold load_table;f_equal;apply(proj1 Frame);right;right;unfold contained_word.
destruct Tables as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & Top & First & _).
pose proof(w2n_lt h);rewrite frame_slot_offset by lia;lia. }
split;[exact(startup_precompile_stack input ctxt s0 k site x ev rec args _ ls rt r y D Cx Rx Here Enter Stack Fr Run Flow)|].
refine(conj (runtime_cells_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp top Tables Ptr Stop Align Span
(Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte Frame)(conj _ _)).
- exists floor;unfold child_access_rows;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+ exact(truncate_row_segments x y floor a Ra Dom Byte (fun p n c S=>Keep p n c(or_introl S))).
+ exact(truncate_row_segments x y floor b Rb Dom Byte (fun p n c S=>Keep p n c(or_intror S))).
- unfold child_message_links;rewrite !C,!H by auto;exact Links.
Qed.
End Pre.
End Qz3499.

Module Qz349a.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz349a.

Module Qz349b.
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
Import Qzd65 Qz8b7 Qzef6 Qzf0c Qz1218 Qz4a Qzde Qz23 Qz473 Qz331f Qzf26 Qz18 Qz5d5 Qz616 Qz3dc Qze1 Qz31e Qz81 Qz6f5 Qze3 Qz3496 Qz261e Qz5 Qz670 Qzc08 Qz1e Qz3497 Qz1f53 Qz3498 Qz159 Qzeed.
Import Qz3499 Qz165b Qz23eb Qz150a Qze99 Qze97 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Pre.
Context (en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).

Theorem root_precompile_cells input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) prologue en ->frame_record ev ->
startup_pre_cells en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D Root Fr site args x ls rt r y hp Here At Enter Run Flow Time (Stack & Tables & _) Ptr.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Tables as(h & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory y addr=memory x addr).
{ intros addr Above Below.
exact(paid_dispatch_word input ctxt s0 k en (set_locals ls(dec_clock x)) ev bs hp addr r y D Root Visit (proj1 Stack) Fr Bs Ptr Lim Above Below Run Flow). }
split.
- intros addr [[L E]|[[L E]|[L E]]];apply Keep;lia.
- intros old' fresh' warm' _ _ _ Group row base len addr I Seg [Low End].
destruct(proj1 Group row I)as(Ready & Apart).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(table_segment_above_prefix x hp row bs base len Ready Seg (Apart _ _ base len Prefix Seg)).
destruct Ready as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Upper).
apply Keep;lia.
Qed.
End Pre.
End Qz349b.

Module Qz349c.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz349c.

Module Qz349d.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1321 Qz54 Qz159 Qz4f.
Open Scope N_scope.


Import Qzf0d Qz159.
Import Qz182e Qz1395 Qz1828.

Import Qz225b Qz220a Qz220e.

Lemma reservation_rebase {F}(x:state 64 F)bs tx msg fence first owns fence' first' hp:
runtime_tables_owning x bs tx msg fence first owns ->heap_ptr_at x hp ->
w2n tx+72<=w2n fence' ->w2n fence'<=w2n msg ->w2n msg+176<=w2n first' ->
w2n first'+88<=w2n hp ->runtime_tables_owning x bs tx msg fence' first' owns.
Proof.
intros(h & os & fs & ws & H & Al & Max & BsTx & _ & _ & _ & _ & Rest) Ptr A B C D.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists hp,os,fs,ws;exact(conj Ptr(conj Al(conj Max(conj BsTx(conj A(conj B(conj C(conj D Rest)))))))).
Qed.
End Qz349d.

Module Qz349e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qz54 Qz14f9 Qz12a1 Qze50.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.
Import Qze99 Qz2264 Qz349d Qz1f3e Qzd65 Qze97.
End Qz349e.

Module Qz349f.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Import Qze1 Qz3 Qz349c Qz349e Qz1f3e Qze5f Qz30ad Qz31e Qzf26 Qz670 Qzc08 Qze3 Qz18 Qz8b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz349f.

Module Qz34a0.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Import Qze1 Qz3 Qz349c Qz349e Qz1f3e Qze5f Qz30ad Qz31e Qzf26 Qz670 Qzc08 Qze3 Qz18 Qz8b1.
Import Qz349f Qz18b3 Qz1fe6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz34a0.

Module Qz34a1.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qze99 Qze97 Qz5 Qz670 Qzc08 Qz159 Qzd60 Qz8c5 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.

Import Qz6a5 Qz261e Qzef6 Qzf0c Qzed2 Qz6f5 Qzde Qz4a Qzd4.
Import List.
Import ListNotations.

Import Qze98 Qzddd Qz184 Qz1828.

Import Qz261f Qz1343 Qzf21.
Lemma stable_warm_linked {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
stable_warm s t msg ->
forall base len addr,(instance_segments a base len \/instance_segments b base len) ->
contained_word base len addr ->memory t addr=memory s addr.
Proof.
intros((hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & Group & _) &
(floor & Access) & Links)(_ & _ & _ & Keep).
destruct(rollback_warm_members s hp floor ev msg old fresh warm a b _ Rows Group Access Links)as(-> & _).
destruct(Keep hp Ptr)as(stop & _ & _ & W).
specialize(W [a;b] Rows (fun r I=>proj1(proj1 Group r (in_or_app _ _ _ (or_intror I))))).
intros base len addr [Seg|Seg] Word.
- exact(W a (or_introl eq_refl) base len addr Seg Word).
- exact(W b (or_intror(or_introl eq_refl)) base len addr Seg Word).
Qed.
End Qz34a1.

Module Qz34a2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz220f Qz2258 Qz220a Qz2262 Qz2209 Qz3 Qz1eb6 Qz1 Qz150a Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz1ec4 Qz18 Qz186f Qzdf7 Qze89 Qz1ec6 Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import Qz261f Qzddd Qz159.
End Qz34a2.

Module Qz34a3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qz54 Qz14f9 Qz12a1 Qze50.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.
Import Qze99 Qz2264 Qz349d Qz1f3e Qzd65 Qze97.

Import Qz261f Qz34a2 Qz1ed0.
End Qz34a3.

Module Qz34a4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e51 Qz1d56 Qzcca Qzce7 Qz6ad Qz876 Qz8e6 Qz32a Qz8eb Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qz8f2 Qz6ac Qzd52 Qzd54 Qz450 Qz23 Qze97 Qz4f Qz3dc Qz1ed0 Qz12ab Qz1ebf Qzd4 Qz10d5 Qzdf7 Qz8f3.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1f3e Qz44f.


Import Qz233a.
Definition address_index_at {F}(en:state 64 F) msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\gas_cell en msg 16=panSem.Word sender /\
gas_cell en msg 32=panSem.Word recipient /\
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) /\(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient) /\
storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Definition address_index_rows {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
gas_cell en msg 16=panSem.Word sender /\gas_cell en msg 32=panSem.Word recipient /\
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) /\(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient).

Theorem initialized_address_index_rows input ctxt s0 k en msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue en ->address_index_rows en msg ->address_index_at en msg.
Proof.
intros D start At(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & recipient &
Live & Journal & From & To & Sender & Recipient).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good prologue_requires_initialization At)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Msg & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(buf & G & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
exists block,pl,rows,n,bo,arr,tx,j,builder,fence,first,sender,recipient.
split;[exact Live|split;[exact Sponge|split;[exact From|split;[exact To|split;[exact Sender|split;[exact Recipient|]]]]]].
split;[split;lia|split;[rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key|]].
split;[lia|split;[exact BeforeTx|split]].
- rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J.
- rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap.
Qed.
End Qz34a4.

Module Qz34a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qzd65 Qzdef Qz4f5 Qzd4 Qz3 Qz1eaa Qz1ead Qz16e8 Qz318 Qz16a Qz12a4 Qz18 Qzdf7 Qze78 Qze89 Qz2ac Qz123e Qz12a3 Qze1 Qz31e Qze38 Qz81 Qz129a Qz55 Qze97 Qz5 Qz670 Qz261f Qz2622 Qz2621 Qz2620 Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz173 Qz129d Qz8c5 Qz1e69.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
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

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem stable_clear_prefix {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
stable_warm en caller msg.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.

set(P:=fun s=>stable_warm en s msg).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Cov;exact(stable_warm_trans en s t msg Cov (stable_warm_data s t msg (f_equal fst Data)(f_equal snd Data) Dom Byte)). }
assert(Seed:P en)by exact(stable_warm_frame en en msg eq_refl).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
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
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).

pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
refine(stable_warm_trans en z t msg (Same s z eq_refl eq_refl eq_refl Live) _).
refine(stable_warm_set z t bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
storage_mark_row tab key (n2w 1) ret Tables _ (or_introl(conj MemberMark Field))
(path_mapped _ _ _ _ Map Entered) T K V Run).
right;auto.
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
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).

exact(stable_warm_trans en z t msg (Same s z eq_refl eq_refl eq_refl Live)
(stable_warm_owned z t bs pl rows n bo arr tx log builder msg fence first hp hp (block_key_address bs) 64
Tables Ptr Stop (N.le_refl _) Buffer (proj2 Order) Domain Byte Writes)).
Qed.
End Qz34a5.

Module Qz34a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qzd4 Qz3 Qz1 Qz4a Qz18 Qz1395 Qze9a Qze9f Qze97 Qz5 Qz670 Qzc08 Qzd5f Qz261f Qz6a5 Qz159 Qzd60 Qz8c5.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import lemmas.
Local Opaque evaluate guest_table.
Theorem stable_warm_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec dst ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->stable_warm s t msg.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Member Slot M T Run.
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & target & post & Fresh & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.

assert(U:List.In target(front++target::tail))by apply in_elt.
pose proof(runtime_delete_writes s t target hp ret (proj1(proj1 Gr target U))(proj1 M)T Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(conj Domain(conj Byte(conj _ _))).
{ intros i Off;apply Keep;intros(c & k & Hit & [Lo Hi]).
assert(Owner:message_table_regions bs pl rows n bo arr tx log builder fence first fence (w2n first-w2n fence))by(right;auto).
pose proof(proj2(proj1 Gr target U) _ _ c k Owner Hit)as Sep.
unfold segment_apart in Sep;rewrite frame_slot_offset in Lo,Hi by(pose proof(w2n_lt hp);lia);lia. }
intros h H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Stop:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M) Run);exact Ptr).
exists hp;split;[exact Stop|split;[apply N.le_refl|]].
intros ws Binding Live r InR b len a Seg Cell.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s hp hp msg _ _ _ Binding Warm Live (fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R.
assert(Ne:table_address target<>table_address r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }

apply Keep;intros(c & k & Hit & [Lo Hi]).
pose proof(proj2 Gr target r U R Ne b len c k Seg Hit)as Sep.
unfold segment_apart in Sep;unfold contained_word in Cell;lia.
Qed.
End Qz34a6.

Module Qz34a7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qzd65 Qzd4 Qz3 Qz16e2 Qzd52 Qzdcd Qz18 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz16de Qze97 Qz261f Qz34a6 Qz2622 Qz2621 Qz6a5 Qz129f Qz129d Qz8c5.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem stable_jdel {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
stable_warm s t msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(stable_warm_data s t msg (f_equal fst Early)(f_equal snd Early) Domain Byte).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).

refine(stable_warm_trans s z t msg _ (stable_warm_trans z last t msg _ (stable_warm_frame last t msg Exit))).
+ exact(stable_warm_owned s z bs pl rows n bo arr tx log builder msg fence first hp stop log journal_bytes Layout Ptr Stop (proj1 Span)
Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia))).
+ exact(stable_warm_delete z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab value
Tables Member Slot (path_mapped _ _ _ _ Map Seen) T Eval).
Qed.
End Qz34a7.

Module Qz34a8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz220f Qz225a Qz220a Qzd4 Qz3 Qz1ead Qzd52 Qz18 Qzdf7 Qz12a3 Qz129a Qz54 Qz55 Qze97 Qz8f2 Qz1eb3 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Import Qz261f Qz2621 Qz34a5 Qz34a7.
Theorem stable_destroy_storage {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
stable_warm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(stable_warm_data en t msg (f_equal fst Early)(f_equal snd Early) Domain Byte).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).

refine(stable_warm_trans en caller t msg _ (stable_warm_trans caller z t msg (stable_warm_frame caller z msg Entry)
(stable_warm_trans z last t msg _ (stable_warm_frame last t msg Exit)))).
+ exact(stable_clear_prefix en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity)).
+ exact(stable_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval).
Qed.
End Qz34a8.

Module Qz34a9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz229a Qz2430 Qz182f Qz225b Qz3 Qz1e6a Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz5 Qz670 Qz8f2 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69.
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


Import Qz233a Qz2623 Qz261f Qz2621 Qz34a8.
Theorem reserved_address_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->reserved_address_key en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations en t bs tx msg fence first /\
stable_warm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
preserves_reservations en st bs tx msg fence first /\
stable_warm en st msg).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Pass & Warm);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(transfer_data u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
exact(stable_warm_trans en u v msg Warm (stable_warm_data u v msg (f_equal fst Data)(f_equal snd Data) Dom Byte)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Pass & Warm).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr (reserved_address_key_keep en u _ _ _ _ _ _ Pass CK) Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
exact(stable_warm_trans en u v msg Warm KeepMessage).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
exact(stable_warm_trans en u v msg Warm (stable_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
exact(returning_indexed_commit_frame en t ret P Code Same Writers Run (conj Ready(conj Reads(conj Floor(conj Links(conj (fun _ H=>H)(stable_warm_frame en en msg eq_refl))))))).
Qed.
End Qz34a9.

Module Qz34aa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz2260 Qz220a Qzd4 Qz3 Qz1eaf Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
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


Import Qz261f Qz2622 Qz34a8.
Theorem stable_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
stable_warm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
stable_warm en st msg).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (stable_warm_trans en u v msg Cov (stable_warm_data u v msg (f_equal fst Data)(f_equal snd Data) Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (stable_warm_trans en u v msg Cov _))))).

exact(stable_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (stable_warm_trans en u v msg Cov _))))).
exact(stable_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (stable_warm_data en en msg eq_refl eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End Qz34aa.

Module Qz34ab.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz2261 Qz220a Qz2254 Qz3 Qz1e67 Qz1eb6 Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz129a Qze97 Qz12ab Qz8f2 Qz6ac Qz129f Qz129d Qz8c5 Qz1e69 Qz1eb8.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Import Parameters.

Import Qz261f Qz34aa.
Theorem stable_account_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")address ->separated_account_commit_key tx address ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
stable_warm en t msg.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(stable_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en from address (proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold has_word in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End Qz34ab.

Module Qz34ac.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz2262 Qz229a Qz24ce Qz2431 Qz2430 Qz2254 Qz225b Qz3 Qz1eb6 Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz5 Qz12ab Qz8f2 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69 Qz1eb8.
Open Scope N_scope.


Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).


Import Qz261f Qz233a Qz34a9 Qz34ab Qz182f.
Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).


Import Parameters.

Theorem warm_key_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_account_commit_key tx sender \/reserved_address_key z bs tx msg fence first sender) ->
(separated_account_commit_key tx recipient \/reserved_address_key z bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\preserves_reservations z t bs tx msg fence first /\stable_warm z t msg.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(transfer_table_bindings_at_reached en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_account_commit_key tx key \/reserved_address_key z bs tx msg fence first key)).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map) Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key & Addr & [Sep|Own]).
- destruct(commit_with_message z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.

exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))
(conj(fun X V=>proj1(proj2 Step X V))(stable_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run))).
- destruct(reserved_address_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New & NewIndexes & NewFloor & NewLinks & Keep & Warm).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep Warm)).
Qed.
End Qz34ac.

Module Qz34ad.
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
Import Qz8c3 Qz1c6 Qz8d7 Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz4a Qz23 Qz1299 Qz1297 Qz1282 Qz1281 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qze1c Qz1c4f Qz2ac Qz5d5 Qzcdb Qz81 Qzf19 Qz54 Qz1395 Qze3 Qz165b Qze97 Qz1828 Qz12ad Qz5 Qz1e Qz261f Qz2621 Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma stable_warm_interval {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->stable_warm s t msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & Warm & Gr & _) H P Le D B Keep.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
refine(conj D(conj B(conj _ _))).
- intros off [->| ->];unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg [Low End].
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s hp hp msg _ _ _ Binding Warm Live (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _ (or_intror I)))as(Ready & Apart).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(table_segment_above_prefix s hp r bs base len Ready Seg (Apart _ _ base len Prefix Seg)).
pose proof(ready_segments_below s hp r base len Ready Seg).
apply Keep;lia.
Qed.

Lemma stable_pin {F}(origin s t:state 64 F)(bs tx msg:word 64):
state_frame t=state_frame s ->stable_warm origin s msg ->stable_warm origin t msg.
Proof. intros E I;exact(stable_warm_trans _ _ _ _ I(stable_warm_frame _ _ _ E)). Qed.

Lemma stable_account_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:
let RM:=fun x=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
stable_warm origin s msg ->
(RM t /\stable_warm origin t msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run Init.
assert(Post:RM t /\linked_account_reads t tx /\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A & Hi & Fit)|Heap].
- destruct(high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt & At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt & At).
split;[exact Rt|destruct phase].
+ split;[|intro E;right;exact At]. destruct At as(h & r & H & S & Tr & W & _);exists h,r;auto.
+ split;[exact At|discriminate]. }
destruct Post as(R & PostIndex & Repeat).
refine(conj(conj R _) Repeat).

exact(stable_warm_trans _ _ _ _ Init(stable_account_mark s t bs pl rows n bo arr tx log builder msg fence first addr R0 M K Run)).
Qed.

Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>stable_warm origin x msg).
Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t /\Pin t.

Lemma stable_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(stable_pin origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(stable_pin origin s mark bs tx msg Entry Init)as Pm.

pose proof(stable_warm_trans _ _ _ _ Pm(stable_block_mark mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Mm Write))as Pz.
destruct(Witness before done_ ret AtWitness (runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)
Read (stable_pin origin marked before bs tx msg Next Pz))as(_ & End).
exact(stable_pin origin done_ t bs tx msg Exit End).
Qed.

Lemma stable_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(stable_account_reads origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A & PhaseU).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(stable_pin origin u t bs tx msg Same (proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(stable_account_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM (stable_pin origin u mark bs tx msg Entry (proj2 A)))as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(stable_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read (proj2 C))as D.
exact(stable_pin origin last t bs tx msg Exit D).
Qed.
End Account.

Theorem located_optional_stable origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
stable_warm origin s msg ->stable_warm origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(stable_optional bs pl rows n bo arr tx log builder msg fence first origin
(function_body guestFn_get_account_optional) s Ms _ s t key ret (reached_root _ _) RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].

exact(stable_warm_trans _ _ _ _ I(stable_warm_interval x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn (proj1 Span) Dom Be Keep)).
Qed.
End Qz34ad.

Module Qz34ae.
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
Import Qz1c5b Qz2258 Qz24dd Qz225e Qz3 Qz1 Qz44f Qz1ebf Qz12bc Qz186f Qz185e Qz1c4f Qz5d5 Qz81 Qze3 Qze99 Qze97 Qz5 Qz12ab Qz1e Qz261f Qz2621 Qz34ad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(function_body guestFn_get_account).
Theorem stable_getter input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start account s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->separated_block_account_key bs key ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
stable_warm s t msg.
Proof.
intros D start At U P Run Time Floor Addr Range (R & Ix & _ & Links).
assert(Mode:lookup_key s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(key_facts_of_lookup s bs tx key Ix Mode)as(Tx & Bl).

set(Tables:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u /\stable_warm s u msg).
refine(proj2 (returning_account_frame_k input ctxt initial k account s s t ret Q D At
(reached_root _ _)(conj R (stable_warm_frame s s msg eq_refl)) _ _ _ _ Run)).
- intros u w Frame (L & Read).
exact(conj(proj1(peers_frame bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(stable_pin s u w bs tx msg Frame Read)).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Read) F.
pose proof(runtime_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(stable_warm_trans _ _ _ _ Read(stable_warm_interval u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After (proj1 Span) Dom Byte (fun a _=>Keep a))).
- intros en last rv Here Fr Ad (L & Read) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(account_key_phase_frame true s en tx key Fr Tx)as Te.
pose proof(account_block_key_frame_k s en bs key Fr Bl)as Be.
split.
+ exact(proj1(optional_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L _ L)).
+ exact(located_optional_stable s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L Read).
Qed.
End Qz34ae.

Module Qz34af.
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
Import Qz8c3 Qz2224 Qz22f3 Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz203d Qze3 Qze97 Qz12ad Qz5 Qzc08 Qz1e Qz6a5 Qzd60 Qz8c5.
Import Qzd4 Qz159 Qz24dc Qz24dd Qz27be Qz27ae Qz27c1 Qzf19 Qz54 Qze99 Qz1665.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz261f Qz2621 Qz34ad.
Theorem resident_optional_stable origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
stable_warm origin s msg ->stable_warm origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (fun x=>stable_warm origin x msg) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run Init)).

- intros x y R E I;exact(stable_pin origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
exact(stable_warm_trans _ _ _ _ I (stable_account_mark x y bs pl rows n bo arr tx log builder msg fence first addr R Mx A Mark)).
- intros x y addr v R T Mx Kx A Mark I.
exact(stable_warm_trans _ _ _ _ I (stable_block_mark x y bs pl rows n bo arr tx log builder msg fence first v R Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].

exact(stable_warm_trans _ _ _ _ I(stable_warm_interval x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn (proj1 Span) Dom Be Keep)).
Qed.
End Qz34af.

Module Qz34b0.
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
Import Qz1c5b Qz2258 Qz24dd Qz225e Qz3 Qz1 Qz44f Qz1ebf Qz12bc Qz186f Qz185e Qz1c4f Qz5d5 Qz81 Qze3 Qze99 Qze97 Qz5 Qz12ab Qz1e Qz261f Qz2621 Qz34ad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(function_body guestFn_get_account).
Import Qz34af Qz24cc Qz203d.
Theorem stable_resident_getter input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start account s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
stable_warm s t msg.
Proof.
intros D start At U P Run Time Floor Addr Tx Bl (R & Ix & _ & Links).
set(Tables:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u /\stable_warm s u msg).
refine(proj2 (returning_account_frame_k input ctxt initial k account s s t ret Q D At
(reached_root _ _)(conj R (stable_warm_frame s s msg eq_refl)) _ _ _ _ Run)).
- intros u w Frame (L & Read).
exact(conj(proj1(peers_frame bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(stable_pin s u w bs tx msg Frame Read)).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Read) F.
pose proof(runtime_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(stable_warm_trans _ _ _ _ Read(stable_warm_interval u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After (proj1 Span) Dom Byte (fun a _=>Keep a))).
- intros en last rv Here Fr Ad (L & Read) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(table_resident_key_frame s en tx 8 20 key Fr Tx)as Te.
pose proof(table_resident_key_frame s en bs 72 20 key Fr Bl)as Be.
split.
+ exact(proj1(resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L _ L)).
+ exact(resident_optional_stable s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L Read).
Qed.
End Qz34b0.

Module Qz34b1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz220f Qz2258 Qz220a Qz24cd Qz229a Qz24cf Qz2453 Qz2209 Qz225e Qz220e Qz182f Qz225b Qz3 Qz1eb6 Qz1 Qz150a Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz1ec6 Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Open Scope N_scope.


Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.

Import Qzddd Qz159 Qz261f Qz2621 Qz233a Qz34ac Qz34ae Qz34b0 Qz3152.
Theorem stable_key_move input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\stable_warm en fin msg.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ preserves_reservations en x bs tx msg fence first /\stable_warm en x msg).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }

apply(returning_transfer_observed en fin P value M (conj Live (conj (fun X V=>V) (stable_warm_frame en en msg eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Pass & Word).
refine(conj(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+ intros X V;exact(proj1(relocation_data x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+ exact(stable_warm_trans en x y msg Word (stable_warm_data x y msg (f_equal fst Same) (f_equal snd Same) Domain Byte)).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Pass & Word) Frame Upper _ _.
refine(conj(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+ intros X V;exact(proj1(relocation_heap x y bs tx msg fence first hp top Frame X(Pass X V))).
+ refine(stable_warm_trans en x y msg Word(stable_warm_heap x y msg hp top Frame _)).
destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & End & Limit & _).
unfold heap_ptr_at in Ptr;rewrite (table_heap_before _ _ _ _ Frame)in Ptr;injection Ptr as <-;lia.
- intros site args Here x body ls rt r y At (Tables & Pass & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/reserved_address_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(reserved_address_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(reserved_address_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).

assert(Out:R y /\preserves_reservations z y bs tx msg fence first /\stable_warm z y msg).
{ destruct Safe as[K|K].
- destruct(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Own & _).
exact(conj Post(conj Own(stable_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz))).
- destruct(reserved_account_frames input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Own & _).
destruct(reserved_address_key_reads z bs tx msg fence first key K (proj1(proj2 Tz)))as(Tx & Bl).
exact(conj Post(conj (fun X V=>proj1(Own X V))(stable_resident_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr Tx Bl Tz))). }
destruct Out as(Post & Own & Warm).
exact(conj Post(conj (fun X V=>Own X(Oz X V))(stable_warm_trans en x y msg Word
(stable_warm_trans x z y msg (stable_warm_frame x z msg eq_refl) Warm)))).
- intros u last rv Seen (Ready & Pass & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/reserved_address_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/reserved_address_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(reserved_address_key_keep en u _ _ _ _ _ _ Pass K)]. }
destruct(warm_key_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Own & Upper).

exact(conj New(conj (fun X V=>Own X(Pass X V))(stable_warm_trans en u last msg Word Upper))).
Qed.
End Qz34b1.

Module Qz34b2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qz54 Qz14f9 Qz12a1 Qze50.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.
Import Qz2264 Qz1f3e Qzd65.

Import Qz261f Qz34a2 Qz1ed0.

Import Qz233a Qz34b1 Qz34a4 Qz349d Qz182f Qz220d Qze97 Qze99 Qzf0d Qz159.
Lemma stable_other_reservations {F}(x y:state 64 F)bs tx msg fence first owns fence' first' other:
stable_warm x y msg ->preserves_reservations x y bs tx msg fence first ->
runtime_tables_owning x bs tx msg fence first owns ->
runtime_tables_owning x bs tx msg fence' first' other ->
runtime_tables_owning y bs tx msg fence' first' other.
Proof.
intros (_ & _ & _ & Cov) Rel(hp & _ & _ & _ & Ptr & _ & _ & _ & T & Fm & M & B & _) X.
pose proof X as(h & _ & _ & _ & H & _ & _ & _ & T' & Fm' & M' & B' & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(Cov hp Ptr)as(stop & Stop & Span & _).
pose proof(reservation_rebase x bs tx msg fence' first' other fence first hp X Ptr T Fm M B)as Y.
exact(reservation_rebase y bs tx msg fence first other fence' first' stop (Rel other Y) Stop T' Fm' M' ltac:(lia)).
Qed.
Theorem stable_key_root input ctxt s0 k lower en ev msg site args x ls rt rv y
bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->active_child en ev ->frame_record ev ->
gas_cell en ev 112=panSem.Word msg ->address_index_rows en msg ->
calls_here site(strlit "move_ether")args ->reached prologue en site x ->
Qz81.entry_call x(strlit "move_ether")args move ls rt ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\
stable_warm x y msg.
Proof.
intros D start U P Pro Ev Fr Msg Index Here Visit Enter Run T Original.
destruct(initialized_address_index_rows input ctxt s0 k en msg D Pro Index)
as(block & pl' & rows' & n' & bo' & arr' & transaction & journal & builder' & fence' & first' & sender & recipient &
Live & Sponge & From & To & SR & RR & Order & Buffer & Before & After & Journal & Cap).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en x site args move ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en x site args move ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(_ & Same & Sender & Recipient).
set(m:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs x=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(J:FLOOKUP(globals m)(strlit "journal")=Some(ValWord journal))by(now rewrite G).
assert(Buf:FLOOKUP(globals m)sk_key=Some(ValWord(block_key_address block)))by(now rewrite G).
assert(Cap':FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(now rewrite G).

assert(Lift:forall key,separated_block_account_key block key \/reserved_address_key en block transaction msg fence' first' key ->
separated_block_account_key block key \/reserved_address_key m block transaction msg fence' first' key).
{ intros key [K|K];[now left|right;refine(reserved_address_key_keep en m _ _ _ _ _ _ _ K)].
intros X H;exact(owning_data_same en m _ _ _ _ _ X H Same Dom (reached_byte_order _ _ _ _ Visit)). }
destruct(stable_key_move input ctxt s0 k m y rv lower block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' sender recipient D At Initial U P Run T Sponge Sender Recipient (Lift _ SR)(Lift _ RR) Order Buf Before After J Cap')as(_ & Pass & Warm).
pose proof(proj1 Initial)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & Tx & _).
pose proof Original as(hp & _ & _ & _ & H & A & L & _ & _ & _ & _ & _ & B0 & Tx0 & _).
change(globals m)with(globals x)in B,Tx;rewrite B0 in B;rewrite Tx0 in Tx;injection B as <-;injection Tx as <-.

split.
- refine(stable_other_reservations m y bs tx msg fence' first'
(message_table_regions bs pl' rows' n' bo' arr' tx journal builder' fence' first') fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Warm Pass (proj1 Initial) _).
exact(runtime_message_frame x m _ _ _ _ _ _ _ _ _ _ _ _ hp hp Original H H A (conj(N.le_refl _)L)
eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)).

- exact(stable_warm_trans x m y msg (stable_warm_data x m msg eq_refl eq_refl eq_refl eq_refl) Warm).
Qed.
End Qz34b2.

Module Qz34b3.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Import Qze1 Qz3 Qz349c Qz349e Qz1f3e Qze5f Qz30ad Qz31e Qzf26 Qz670 Qzc08 Qze3 Qz18 Qz8b1.
Import Qz349f Qz18b3 Qz1fe6.
Import Qz34a0 Qz34a1 Qz34a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz34a4 Qz34b2 Qz261f.
End Qz34b3.

Module Qz34b4.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qz2ac Qz18 Qz23 Qz450 Qz3de Qz2ea Qz771 Qz89b Qz8ae Qz5d5 Qz330 Qz63 Qz2e0 Qz897 Qz899 Qz3b4 Qz3da Qz49e Qz2c2 Qzd4 Qz32b Qz3b5 Qz896 Qz1 Qz4a Qz1da Qzef Qz3b6 Qz3dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzde Qz2c4.
Definition opened_child_layout {F}(t:state 64 F) child:=
frame_record child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Import Qze35 Qzd4 Qz8b1.
Theorem opened_root_pointer input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start root_open x ->
Qz81.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]
frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall m,has_word x(strlit "msg")m ->
gas_cell t child 112=panSem.Word m /\w2n m+176<=scratchStart /\
active_child t child /\exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached Qz1e.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[msg ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & msg & Arg & Msg).
destruct(timed_root_message start x msg C Site Arg)as(proc & Clock & At & Ptr & _).
assert(Ord:clock en<=clock x)by(unfold en;cbn [clock set_locals dec_clock set_clock];lia).
pose proof(process_message_extent start proc msg (lower+1) M (paired_earlier_constructors start (lower+1) M B U P)
ltac:(lia) At Ptr)as Extent.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
intros m Mx;unfold has_word in Mx,Arg;rewrite Mx in Arg;injection Arg as <-.
destruct(heap_message_record_layout en t parent (n2w 0)m _ Me Arena Extent Ev Cur Kind Msg Run)
as(ev & rec & E & Active & Current & Gap & Cells & Value & _).
injection E as <-;exact(conj Value(conj Extent(conj Active(ex_intro _ rec(conj Current Gap))))).
Qed.
End Qz34b4.

Module Qz34b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qz1731 Qz8b1 Qze7c Qz4b7 Qz614 Qz3d2 Qz23 Qze3 Qz31b Qz5d5 Qz63 Qz186f.

Import Qz1da Qz621 Qz18ae Qz18a5 Qz171a Qz18ad Qz18af Qz18b1 Qz18b2 Qz8af Qz18b3 Qzf1b Qzd0e Qzaaf Qzaae Qzab0 Qzaaa Qzd08 Qz4e8 Qze34 Qz81 Qz31e Qz618 Qz4a Qz450 Qze7b Qz477 Qz55.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fe6 Qz1ff6 Qz1fc7.

Import Qz19a5 Qz2ea Qz896 Qz34b4 Qz3b4 Qz328 Qze93 Qz10 Qzc Qzf2.

Import Qz4f Qz233a Qz34a4 Qz12a0 Qzddd Qz159 Qz220e Qze50 Qz12ab Qz1ebf Qz54.
Lemma address_rows_copy {F}(s en:state 64 F)msg:
globals en=globals s ->memaddrs en=memaddrs s ->be en=be s ->
(forall a,w2n a+8<=scratchStart ->memory en a=memory s a) ->
address_index_rows s msg ->address_index_rows en msg.
Proof.
intros G D B Keep (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & recipient &
(R & Ix & Fl & Links) & J & From & To & SR & RR).
pose proof R as(hp & old & fresh & warm & Ptr & A & Limit & _ & _ & _ & Mf & Fh & _).
assert(Frame:table_heap_frame s en hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact A|split;[apply N.le_refl|exact Limit]|now rewrite G|now rewrite G|exact D|exact B|].
intros q Low;apply Keep;change(w2n heap_limit)with scratchStart in Limit;lia. }
assert(Lift:forall key,separated_block_account_key bs key \/reserved_address_key s bs tx msg fence first key ->
separated_block_account_key bs key \/reserved_address_key en bs tx msg fence first key).
{ intros key [K|K];[now left|right;refine(reserved_address_key_keep s en _ _ _ _ _ _ _ K)].
intros X H;exact(proj1(relocation_heap s en bs tx msg fence first hp hp Frame X H)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,recipient.
refine(conj(indexed_table_heap_frame s en bs pl rows n bo arr tx log builder msg fence first hp hp R Ix Fl Links Frame)
(conj _ (conj _ (conj _ (conj(Lift _ SR)(Lift _ RR)))))).
- now rewrite G.
- unfold gas_cell;rewrite(table_older_words _ _ _ _ Frame);[exact From|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- unfold gas_cell;rewrite(table_older_words _ _ _ _ Frame);[exact To|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qz34b5.

Module Qz34b6.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Import Qze1 Qz3 Qz349c Qz349e Qz1f3e Qze5f Qz30ad Qz31e Qzf26 Qz670 Qzc08 Qze3 Qz18 Qz8b1.
Import Qz349f Qz18b3 Qz1fe6.
Import Qz34a0 Qz34a1 Qz34a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz34a4 Qz34b2 Qz261f.
Import Qz34b3 Qz34b5 Qz1c7 Qze50.
End Qz34b6.

Module Qz34b7.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Import Qze1 Qz3 Qz349c Qz349e Qz1f3e Qze5f Qz30ad Qz31e Qzf26 Qz670 Qzc08 Qze3 Qz18 Qz8b1.
Import Qz349f Qz18b3 Qz1fe6.
Import Qz34a0 Qz34a1 Qz34a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz34a4 Qz34b2 Qz261f.
Import Qz34b3 Qz34b5 Qz1c7 Qze50.
Import Qz61a Qz473 Qzaad Qz616 Qz4f5 Qz56 Qz36d Qz60c Qz479 Qzab4 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Import Qz1731 Qz8b1 Qze7c Qz4b7 Qz614 Qz3d2 Qz23 Qze3 Qz31b Qz5d5 Qz63 Qz186f.

Import Qz1da Qz621 Qz18ae Qz18a5 Qz171a Qz18ad Qz18af Qz18b1 Qz18b2 Qz8af Qz18b3 Qzf1b Qzd0e Qzaaf Qzaae Qzab0 Qzaaa Qzd08 Qz4e8 Qze34 Qz81 Qz31e Qz618 Qz4a Qz450 Qze7b Qz477 Qz55.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fe6 Qz1ff6 Qz1fc7.

Import Qz19a5 Qz2ea Qz896 Qz34b4 Qz3b4 Qz328 Qze93 Qz10 Qzc Qzf2.

Import Qz34b6.
End Qz34b7.

Module Qz34b8.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Import Qze1 Qz3 Qz349c Qz349e Qz1f3e Qze5f Qz30ad Qz31e Qzf26 Qz670 Qzc08 Qze3 Qz18 Qz8b1.
Import Qz349f Qz18b3 Qz1fe6.
Import Qz34a0 Qz34a1 Qz34a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz34a4 Qz34b2 Qz261f.
Import Qz34b3 Qz34b5 Qz1c7 Qze50.
Import Qz61a Qz473 Qzaad Qz616 Qz4f5 Qz56 Qz36d Qz60c Qz479 Qzab4 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Import Qz1731 Qz8b1 Qze7c Qz4b7 Qz614 Qz3d2 Qz23 Qze3 Qz31b Qz5d5 Qz63 Qz186f.

Import Qz1da Qz621 Qz18ae Qz18a5 Qz171a Qz18ad Qz18af Qz18b1 Qz18b2 Qz8af Qz18b3 Qzf1b Qzd0e Qzaaf Qzaae Qzab0 Qzaaa Qzd08 Qz4e8 Qze34 Qz81 Qz31e Qz618 Qz4a Qz450 Qze7b Qz477 Qz55.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fe6 Qz1ff6 Qz1fc7.

Import Qz19a5 Qz2ea Qz896 Qz34b4 Qz3b4 Qz328 Qze93 Qz10 Qzc Qzf2.

Import Qz34b6.
Import Qz34b7 Qz2d78 Qz776.
End Qz34b8.

Module Qz34b9.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Import Qze1 Qz3 Qz349c Qz349e Qz1f3e Qze5f Qz30ad Qz31e Qzf26 Qz670 Qzc08 Qze3 Qz18 Qz8b1.
Import Qz349f Qz18b3 Qz1fe6.
Import Qz34a0 Qz34a1 Qz34a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz34a4 Qz34b2 Qz261f.
Import Qz34b3 Qz34b5 Qz1c7 Qze50.
Import Qz61a Qz473 Qzaad Qz616 Qz4f5 Qz56 Qz36d Qz60c Qz479 Qzab4 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Import Qz1731 Qz8b1 Qze7c Qz4b7 Qz614 Qz3d2 Qz23 Qze3 Qz31b Qz5d5 Qz63 Qz186f.

Import Qz1da Qz621 Qz18ae Qz18a5 Qz171a Qz18ad Qz18af Qz18b1 Qz18b2 Qz8af Qz18b3 Qzf1b Qzd0e Qzaaf Qzaae Qzab0 Qzaaa Qzd08 Qz4e8 Qze34 Qz81 Qz31e Qz618 Qz4a Qz450 Qze7b Qz477 Qz55.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fe6 Qz1ff6 Qz1fc7.

Import Qz19a5 Qz2ea Qz896 Qz34b4 Qz3b4 Qz328 Qze93 Qz10 Qzc Qzf2.

Import Qz34b6.
Import Qz34b7 Qz2d78 Qz776.
Import Qz34b8.
End Qz34b9.

Module Qz34ba.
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
Import Qz21bc Qz2299 Qz182f Qzd4 Qz1386 Qz1ebf Qz19a8 Qz129a Qzed2 Qz1379 Qz203d Qze97 Qzf0d Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5.
Open Scope N_scope.





Import Qze99 Qzc06 Qz233a Qz662 Qz673 Qz670 Qz1fe2.
Lemma owned_address_reservation {F}(s:state 64 F)bs tx msg fence first addr owns:
aligned 3 addr ->owned_query 20 owns addr ->runtime_tables_owning s bs tx msg fence first owns ->
reserved_address_key s bs tx msg fence first addr.
Proof.
intros Al (Size & Cover)(hp & old & fresh & warm & Ptr & A & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tx & W & Gr & ND & Bounds).
split;[exact Al|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
assert(Lane:forall j,j<20 ->j mod 8=0 ->
exists b len,owns b len /\w2n b<=w2n addr+j /\w2n addr+j+8<=w2n b+len).
{ intros j J Mod.
destruct(Cover _ (ex_intro _ j (conj J eq_refl)))as(b & len & O & L & H).
exists b,len;split;[exact O|].
rewrite(query_cell_address addr 20 j Size J)in L,H.
pose proof(N.div_mod (w2n addr) 8 ltac:(discriminate)).
pose proof(N.div_mod j 8 ltac:(discriminate)).
pose proof(N.div_mod (w2n addr+j) 8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n addr+j) 8 ltac:(discriminate));lia. }
destruct(Lane 0 ltac:(lia) eq_refl)as(b0 & l0 & O0 & L0 & H0).
destruct(Lane 8 ltac:(lia) eq_refl)as(b1 & l1 & O1 & L1 & H1).
destruct(Lane 16 ltac:(lia) eq_refl)as(b2 & l2 & O2 & L2 & H2).
exists (fun p len=>p=addr /\len=24);split;[|auto].
exists hp,old,fresh,warm.
refine(conj Ptr(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tx(conj W(conj _ (conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & Apart);split;[exact R|].
intros b len c k [-> ->] Seg.
pose proof(Apart _ _ c k O0 Seg);pose proof(Apart _ _ c k O1 Seg);pose proof(Apart _ _ c k O2 Seg).
destruct R as(Base & _ & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide c k Seg)as(_ & SizeK & _).
unfold segment_apart in *;lia.
- intros b len [-> ->];pose proof(Bounds _ _ O0);pose proof(Bounds _ _ O2);lia.
Qed.
End Qz34ba.

Module Qz34bb.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Import Qze1 Qz3 Qz349c Qz349e Qz1f3e Qze5f Qz30ad Qz31e Qzf26 Qz670 Qzc08 Qze3 Qz18 Qz8b1.
Import Qz349f Qz18b3 Qz1fe6.
Import Qz34a0 Qz34a1 Qz34a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz34a4 Qz34b2 Qz261f.
Import Qz34b3 Qz34b5 Qz1c7 Qze50.
Import Qz61a Qz473 Qzaad Qz616 Qz4f5 Qz56 Qz36d Qz60c Qz479 Qzab4 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Import Qz1731 Qz8b1 Qze7c Qz4b7 Qz614 Qz3d2 Qz23 Qze3 Qz31b Qz5d5 Qz63 Qz186f.

Import Qz1da Qz621 Qz18ae Qz18a5 Qz171a Qz18ad Qz18af Qz18b1 Qz18b2 Qz8af Qz18b3 Qzf1b Qzd0e Qzaaf Qzaae Qzab0 Qzaaa Qzd08 Qz4e8 Qze34 Qz81 Qz31e Qz618 Qz4a Qz450 Qze7b Qz477 Qz55.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fe6 Qz1ff6 Qz1fc7.

Import Qz19a5 Qz2ea Qz896 Qz34b4 Qz3b4 Qz328 Qze93 Qz10 Qzc Qzf2.

Import Qz34b6.
Import Qz34b7 Qz2d78 Qz776.
Import Qz34b8.

Import alignment.
Import Qz34b9 Qz34ba Qz349d Qz1fe3 Qz8c5 Qz129f Qz129d Qz1281 Qz159.
End Qz34bb.

Module Qz34bc.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qz3 Qzf69 Qz1 Qz618 Qzde Qz31b Qz1281 Qz348f Qz34bb Qz3b8 Qzf21 Qzf26 Qz776 Qz3ba Qz1da Qz3b7 Qz36d Qz3dc Qze93 Qze5f Qz31e Qz81 Qz479 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz34a4 Qz129f Qz129d Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz22e7.
End Qz34bc.

Module Qz34bd.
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
Import List.
Import ListNotations.
Import Qz8b7 Qzd4 Qz3 Qzf69 Qz1 Qz618 Qzde Qz31b Qz1281 Qz348f Qz34bb Qz3b8 Qzf21 Qzf26 Qz776 Qz3ba Qz1da Qz3b7 Qz36d Qz3dc Qze93 Qze5f Qz31e Qz81 Qz479 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz34a4 Qz129f Qz129d Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz22e7.

Import Qz34bc Qz784 Qz348d.

Import Qz18 Qz23 Qz31fa Qz450 Qz5d5.
Definition admission_index_step (start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs /\(caller_table_links m ->caller_table_links env).
End Qz34bd.

Module Qz34be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz207d Qz207e BBCopy Qz22eb Qz1f4d Qz1b56 Qzf0c Qz3 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qzfc Qz480 Qz127b Qz23 Qz31b Qz1310 Qz189a Qzf46 Qzf Qz18 Qz1da Qz46f Qz2ac Qz2ea8 Qz2f68 Qz248f Qz5d5 Qz10 Qz81 Qzf19 Qz54 Qze3 Qze97 Qz5 Qz2f7e Qz1fc6 Qz1e Qzc Qz2f0a Qz2f0b Qz2e95 Qz2eb3 Qz129f Qz129d Qz8c5 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Import ListNotations.

Definition selected_sender_rows(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first /\
child_message_links a ev msg /\readable_target bs tx msg fence first x ev /\
(placed_frame_buffer a ev ->guest_arenas(dec_clock x) ->
forall h pre,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame(dispatch_entry a(n2w(w2n op))) ->
evaluate(before_mark funds_mark(function_body(opcode_decl(w2n op))),h)=(None,pre) ->
lower<=clock pre ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
transaction_fields_after_record pre tx /\
forall spec,List.In spec tx_rows ->linked_transaction_field pre tx spec).

Lemma selected_sender_sound input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->extended_lookup_core [60;59] start lower ->
selected_sender_rows start lower ->selected_transfer_targets start lower.
Proof.
intros D start U P AWH Lookup GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap.
pose proof(lookup_call_part _ _ (lookup_account_part [60;59] _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & Carry).
destruct(selected_warm_links a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj RM(conj Links(conj Targ _))).
intros Pb Arena h pre AtH En Prefix Time.
destruct(Carry Pb Arena h pre AtH En Prefix Time)as(Log & Order & Linked).
destruct(paid_sender_result input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site AtH Body Low Lop (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH)) En Fr Gap Ex Arena Lay Links W1 W2
Pb RM (readable_target_frame bs tx msg fence first x a ev eq_refl Targ) Log Prefix)
as(Pass & (R & _ & Reads) & J).
exact(conj(pass_trans x a pre ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl)Pass)
(conj(conj R(conj Reads(conj Order Linked)))J)).
Qed.
End Qz34be.

Module Qz34bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1f3e Qz1fe5 Qz34bd Qz2d0f Qz5d5 Qz1fe6 Qz1ecd Qz18b3 Qze3 Qz5 Qz2d78 Qz2d05 Qz34be Qz2f7e Qz1e Qz2f0b Qz2e92.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst guest_table evaluate.
End Qz34bf.

Module Qz34c0.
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
Import Qzcc1 Qz2dfd Qzcb8 Qzfda Qz1c2 Qzd4 Qz3 Qz17c Qz1 Qz4ff Qzcc3 Qz450 Qz174e Qz23 Qz31b Qzcc2 Qz1775 Qz1642 Qz18 Qz2ac Qz5d5 Qz81 Qz54 Qz1050 Qze3 Qz5 Qz1e Qz2e64 Qz173 Qz1400 Qz4f.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Definition output_slot_history {F}(start:state 64 F) lower bo off i:=
previous_slot_writes start lower bo off i /\
forall b z h t,reached Qz1e.entry_call start first_system_site b ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
evaluate(beacon_call,b)=(None,z) ->reached first_system_site b history_call_site h ->
state_frame h=state_frame z ->clock h<=clock z ->evaluate(history_call,h)=(None,t) ->
lower<=clock t ->gas_cell t bo off=gas_cell b bo off.
End Qz34c0.

Module Qz34c1.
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
Import Qz2f01 Qz1f3e BBCall Qz2075 Qz206a BBCopy Qz2078 Qz1959 Qzcb8 Qz1f4d Qz1fbc Qz1f0 Qz206b Qz21e5 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz1454 Qz1ef3 Qzf46 Qz8ad Qzf Qz1da Qz46f Qz19fb Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz1fcd Qz1f7 Qz60b Qz2d05 Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2ef0 Qz2f03 Qz2f0b Qz2f1a Qz2e92 Qz2e93 Qz2eb3 Qz63.
Import Qz2ac Qz18 Qz23 Qz5 Qz81 Qz2f1b Qz24b6 Qz1f51 Qz2008 Qz54 Qz188a Qzde.
Import Qz2f1c Qz24e7.
Import Qz2f1d Qz232f.
Import Qz2fa0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qz2f1f Qz127b Qz2ef3 Qz3d1 Qz1374 Qz1bef Qz450 Qz2008.
Import Qz2f01 Qz133c Qz207d Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz1f0 Qz21e5 Qz8b1 Qz31b Qz189a Qz2d79 Qz2d0f Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2ef0 Qz2f03 Qz2f0b Qz2f1b Qz2f1c Qz2f1e Qz2e92 Qz2e93 Qz2eb3 Qz207f.
Import Qz2f20 Qz2f21 Qz2e9a Qz2f0a.
End Qz34c1.

Module Qz34c2.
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
Import Qz2f01 Qz1f3e BBCall Qz2075 Qz206a BBCopy Qz2078 Qz1959 Qzcb8 Qz1f4d Qz1fbc Qz1f0 Qz206b Qz21e5 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz1454 Qz1ef3 Qzf46 Qz8ad Qzf Qz1da Qz46f Qz19fb Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz1fcd Qz1f7 Qz60b Qz2d05 Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2ef0 Qz2f03 Qz2f0b Qz2f1a Qz2e92 Qz2e93 Qz2eb3 Qz63.
Import Qz2ac Qz18 Qz23 Qz5 Qz81 Qz2f1b Qz24b6 Qz1f51 Qz2008 Qz54 Qz188a Qzde.
Import Qz2f1c Qz24e7.
Import Qz2f1d Qz232f.
Import Qz2fa0.
Import Qz2f2e Qz34c1.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qz2f1f Qz127b Qz2ef3 Qz3d1 Qz1374 Qz1bef Qz450 Qz2008.
Import Qz2f01 Qz133c Qz207d Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz1f0 Qz21e5 Qz8b1 Qz31b Qz189a Qz2d79 Qz2d0f Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2ef0 Qz2f03 Qz2f0b Qz2f1b Qz2f1c Qz2f1e Qz2e92 Qz2e93 Qz2eb3 Qz207f.
Import Qz2f20 Qz2f21 Qz2e9a Qz2f0a.
End Qz34c2.

Module Qz34c3.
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
Import Qz2f01 Qz1f3e BBCall Qz2075 Qz206a BBCopy Qz2078 Qz1959 Qzcb8 Qz1f4d Qz1fbc Qz1f0 Qz206b Qz21e5 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz1454 Qz1ef3 Qzf46 Qz8ad Qzf Qz1da Qz46f Qz19fb Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz1fcd Qz1f7 Qz60b Qz2d05 Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2ef0 Qz2f03 Qz2f0b Qz2f1a Qz2e92 Qz2e93 Qz2eb3 Qz63.
Import Qz2ac Qz18 Qz23 Qz5 Qz81 Qz2f1b Qz24b6 Qz1f51 Qz2008 Qz54 Qz188a Qzde.
Import Qz2f1c Qz24e7.
Import Qz2f1d Qz232f.
Import Qz2fa0.
Import Qz2f2e Qz34c1.
Import Qz2f7e Qz34c2.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qz2f1f Qz127b Qz2ef3 Qz3d1 Qz1374 Qz1bef Qz450 Qz2008.
Import Qz2f01 Qz133c Qz207d Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz1f0 Qz21e5 Qz8b1 Qz31b Qz189a Qz2d79 Qz2d0f Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2ef0 Qz2f03 Qz2f0b Qz2f1b Qz2f1c Qz2f1e Qz2e92 Qz2e93 Qz2eb3 Qz207f.
Import Qz2f20 Qz2f21 Qz2e9a Qz2f0a.
End Qz34c3.

Module Qz34c4.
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
Import Qz2f01 Qz1f3e BBCall Qz2075 Qz206a BBCopy Qz2078 Qz1959 Qzcb8 Qz1f4d Qz1fbc Qz1f0 Qz206b Qz21e5 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz1454 Qz1ef3 Qzf46 Qz8ad Qzf Qz1da Qz46f Qz19fb Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz1fcd Qz1f7 Qz60b Qz2d05 Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2ef0 Qz2f03 Qz2f0b Qz2f1a Qz2e92 Qz2e93 Qz2eb3 Qz63.
Import Qz2ac Qz18 Qz23 Qz5 Qz81 Qz2f1b Qz24b6 Qz1f51 Qz2008 Qz54 Qz188a Qzde.
Import Qz2f1c Qz24e7.
Import Qz2f1d Qz232f.
Import Qz2fa0.
Import Qz2f2e Qz34c1.
Import Qz2f7e Qz34c2.
Import Qz2ef1 Qz2f46 Qz34c3.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qz2f1f Qz127b Qz2ef3 Qz3d1 Qz1374 Qz1bef Qz450 Qz2008.
Import Qz2f01 Qz133c Qz207d Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz1f0 Qz21e5 Qz8b1 Qz31b Qz189a Qz2d79 Qz2d0f Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2ef0 Qz2f03 Qz2f0b Qz2f1b Qz2f1c Qz2f1e Qz2e92 Qz2e93 Qz2eb3 Qz207f.
Import Qz2f20 Qz2f21 Qz2e9a Qz2f0a.
End Qz34c4.

Module Qz34c5.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9e Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34c4 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34c5.

Module Qz34c6.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34c5 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34c6.

Module Qz34c7.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34c6 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34c7.

Module Qz34c8.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34c7 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34c8.

Module Qz34c9.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34c8 Qz3490 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34c9.

Module Qz34ca.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34c9 Qz3491 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34ca.

Module Qz34cb.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34ca Qz3494 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34cb.

Module Qz34cc.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34cb Qz3495 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34cc.

Module Qz34cd.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34cc Qz349a Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34cd.

Module Qz34ce.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34cd Qz349c Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34ce.

Module Qz34cf.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34ce Qz34b3 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34cf.

Module Qz34d0.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34cf Qz34b6 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34d0.

Module Qz34d1.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34d0 Qz34b7 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34d1.

Module Qz34d2.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34d1 Qz34b8 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34d2.

Module Qz34d3.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34d2 Qz34b9 Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34d3.

Module Qz34d4.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34d3 Qz34bb Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34d4.

Module Qz34d5.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34d4 Qz34bc Qz348f Qz34bb Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34d5.

Module Qz34d6.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34d5 Qz34bd Qz34bc Qz348f Qz34bb Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34d6.

Module Qz34d7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qz31fb Qz31fa Qz8b7 Qz1623 Qzb04 Qz450 Qz784 Qz19d2 Qz2d9a Qze50 Qz23 Qz31b Qze0 Qz18 Qz1de5 Qz2d9b Qz1de3 Qz2ac Qz5d5 Qz13a3 Qz8c7 Qz81 Qze3 Qz5 Qz1e Qz161d Qz600 Qz159 Qz173 Qz1c7 Qz1014 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Example admission_sender_local:spine_slot environment_mark(strlit "sender")admission_binding=true.
Proof. vm_compute;reflexivity. Qed.

(* ordinary_fresh_invariant without the current transaction's return. *)

Theorem admission_price_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_table_links m ->
exists p,caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m /\
caller_path environment_mark environment_allocation e admission_binding p /\lower<=clock p /\caller_table_links p.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Links.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & hcat & tabcat & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).

destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At ltac:(lia) Head)as(alloc & key & ToAlloc & Hp & Sender & Transfer).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G & C & Words).
pose proof(cut_path_reaches _ _ _ _ _ ToAlloc)as R.
pose proof Group as(h & _ & _ & H & _ & Limit & _ & _ & Bg & Tg & _).
destruct(observed_output_floor (mark_bind "sender" "alloc") _ m alloc sender_allocation (w2n h)
(proj1(proj2 alloc_observers)) (proj1(path_mapped _ _ _ _ M At)) (proj1 alloc_floor_checks)
ltac:(exists h;split;[exact H|lia]) R eq_refl)as(key0 & Hk & Lh & _).
unfold heap_ptr_at in Hk;rewrite Hp in Hk;injection Hk as <-.
destruct Im as((hh & sk & hdr & tab & _ & _ & _ & Ord & _) & _).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor ltac:(lia) ltac:(lia) G C)as(Fit & _ & (Live & Bounds & _) & Sc & Keep).
pose proof Live as(stop & _ & _ & Pstop & _ & _ & _ & _ & Bp & Tsp & _).
pose proof(Bounds stop Pstop key 24 (or_intror(conj eq_refl eq_refl)))as(_ & _ & KeyEnd).
exists p;split;[exact Head|split;[exact Tail|split;[lia|]]].
assert(Grow:w2n h<=w2n stop)by lia.
refine(admission_caller_links m p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group (Gap _ _ _ Group)
Margin ltac:(lia) (ex_intro _ h(ex_intro _ stop(conj H(conj Pstop Grow))))
(reached_domain _ _ _ _ A) (reached_byte_order _ _ _ _ A) _ _ _ Links).
- now rewrite Bp,Bg.
- now rewrite Tsp,Tg.
- intros h0 x Ph Lx Ex Away;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
rewrite Keep by lia;exact(Words h x H Away Ex).
Qed.
End Qz34d7.

Module Qz34d8.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34d6 Qz34bd Qz34bc Qz348f Qz34bb Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz31fa Qz34d7 Qz1623 Qz173 Qz22e7 Qz1281 Qz784 Qze0 Qz13a3.
Definition admission_price_step (start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs /\(forall p,caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation env admission_binding p ->lower<=clock p ->
caller_table_links p ->caller_table_links env).

Lemma admission_from_price input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_price_step start lower ->admission_index_step start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link & Pass).
split;[exact Link|intro Fresh].
destruct(admission_price_links input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells D U P Path Fresh)
as(p & Head & Tail & Time & Live).
exact(Pass p Head Tail Time Live).
Qed.
End Qz34d8.

Module Qz34d9.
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
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdf0.
Import Qzdf1.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.

Import Qzd64 Qzd5e Qzd5d Qz10e4 Qz129f Qz129d Qz1e07 Qz44f Qz1281 Qz1393.

Import Qz22e7 Qz1621 Qz1620.
Import Qzdef Qz8f2.
Lemma scratch_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
pose proof(Apart _ _ _ _ (active_key_region bs pl rows n bo arr tx log builder) Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold segment_apart in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma scratch_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->
(exists hp stop,heap_ptr_at s hp /\heap_ptr_at t stop /\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group BoLo ArrLo (hp & stop & H & P & Le) Dom Byte GB GT Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(scratch_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H BoLo ArrLo I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(scratch_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qz34d9.

Module Qz34da.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).


Import Qz1ddf Qz2fd0 Qz22e9 Qz34d9 Qz22e8 Qz22e7.
Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (ordinary_mark_layout bs pl rows n bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma code_mark_links (s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Le:layout en)by(change(layout(state_frame en));rewrite Entry;exact Layout).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,extra b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }

apply(caller_table_links_frame fin t Exit).
exact(admission_set_links bs pl rows n bo arr tx log buf extra en fin false row (table_address item) addr (n2w 1) rv
Le (caller_table_links_frame s en Entry Links) ltac:(intro E;discriminate E) Member Se Me T K V Fit Query Body).
Qed.

Theorem code_lookup_links (s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- exact(caller_table_links_data s t Data Dom Byte Links).
- pose proof(ordinary_key_scratch_layout s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
apply(caller_table_links_data mid t Final Df Bf).
apply(code_mark_links u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark).
pose proof Layout as((h & _ & _ & H & _) & _).
assert(Hu:heap_ptr_at u h)by(unfold heap_ptr_at;now rewrite Gl).
refine(scratch_caller_links s u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low Bound
(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _))))) Dom Byte _ _ (fun h0 x _ _ _=>Around x) Links);now rewrite Gl.
Qed.
End Code.
Import Qz15e6 Qz1dde Qz10aa Qz1c3 Qz6ad Qzcca.
Theorem admission_get_code_links input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(output_storage_key_binding input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
refine(code_lookup_links bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) Layout _ Key ltac:(lia) ltac:(lia) Run Links).
left;split;[apply active_key_region|lia].
Qed.
End Qz34da.

Module Qz34db.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1df3 Qz121e Qz19cc Qzc85 Qz876 Qz1197 Qz32a Qzccc Qz6ad Qz10aa Qz17c Qz1c3 Qz140b Qzd51.
Local Abbreviation body:=(blob_price_body).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example keep_names:writer_keys_ok price_member names body=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz2fce Qz22e7.
Theorem admission_blob_links input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body s ->
w2n bs<=floor ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(owner & ws & B & W & Space).
pose proof Layout as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _ & _ & Bs & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzccc.block_pointer_after_init) _ _ _ _ Cs
(proj2 Qzccc.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as <-.
assert(Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st body s Cs eq_refl Full));exact W. }
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)
by(intros a Above;exact(blob_price_high_words start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;
specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run). }
assert(Ht:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Grp:active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(active_table_frame s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia)
(Names _ (or_intror(or_introl eq_refl))) (Names _ (or_intror(or_intror(or_introl eq_refl))))
Dom Byte (fun a L _=>High a L)). }

exact(older_caller_links s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Grp h h H Ht
(N.le_refl _) Dom Byte (fun _ x _ L _=>High x L)).
Qed.
End Qz34db.

Module Qz34dc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1dee Qz1ded Qz1dec Qz2d9c Qz11e5 Qzdef Qz10aa Qzcca.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control fee_primitive allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz34da Qz34db Qz2fd0 Qz22e9 Qz22e7.
Theorem linked_admission_suffix input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 key ->w2n tx<=w2n key ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr (L & C & W);split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(caller_table_links_frame u v Fr W)]. }
assert(Calls:lexical_frame_calls checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as(L & Scan & W).
apply(Frame z (state_frame z) eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec)as(Lz & Cz & _);refine(conj Lz(conj Cz _)).

exact(admission_get_code_links input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec W).
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);refine(conj Lz(conj Cz _)).

exact(admission_blob_links input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec W).
- rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);refine(conj Lz(conj Cz _)).

exact(caller_table_links_data en z Data Dom Byte W). }
apply(Frame (state_frame t) t eq_refl).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I (Frame s (state_frame s) eq_refl Initial)).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control checked_account_tail s pair p Sp).
Qed.
End Qz34dc.

Module Qz34dd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Qz1df6 Qz2d83 Qz2d88 Qz2d8a Qz1de1 Qz2325.
Import Qz2d86 Qz2d8b Qz2d8d Qz1631 Qzd2a.
Import Qz2d9d Qz2da0 Qz1dec Qz1de9.

Import Qz2fd0 Qz34dc Qz22e9 Qz22e7.
Theorem price_binding_links input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
has_word p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows p tx h ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links p ->exists bound,child_run admission_binding p after_check bound /\caller_path environment_mark environment_allocation e after_check bound /\

caller_table_links bound.
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0086.Qz1df6.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0086.Qz1df6.check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_linked_tail input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P (reached_trans _ _ _ _ _ _ Out Here) Run ltac:(lia) SB Floor ltac:(lia) Low Buf ltac:(lia) Se Al HKey Empty Q Lp Ce (caller_table_links_frame p en eq_refl Links))
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm & Live).
pose proof Empty as(_ & Htx & _).
destruct(linked_admission_suffix input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Low Buf Code Tx Al ltac:(lia) End (conj Lm(conj Cm Live)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].

exact(caller_table_links_frame last bound Final Sz).
Qed.
End Qz34dd.

Module Qz34de.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qz1de9 Qz2da1 Qz2da2 Qz1dec.
Import Qz2dac Qz1def Qz2d83.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz1393 Qz13a2 Qz118b Qz8c7 Qzd64 Qz8b7 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz8b8 Qz64 Qz159 Qz1c6.
Import Qz13a3.
Import Qz2d91 Qz1626.
Import Qz2d9b Qz2d9a.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Import Qz31fa Qz34dd Qz22e7.
Theorem admission_after_price input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->
caller_table_links p ->
exists bound,child_run admission_binding p after_check bound /\
caller_path environment_mark environment_allocation e after_check bound /\caller_table_links bound.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Head Tail Links.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qz2d7a.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold has_word in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
exact(price_binding_links input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs Links).
Qed.
End Qz34de.

Module Qz34df.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34d8 Qz34bd Qz34bc Qz348f Qz34bb Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz31fa Qz34d7 Qz1623 Qz173 Qz22e7 Qz1281 Qz784 Qze0 Qz13a3.

Import Qz81 Qz34de.
Definition admission_after_check (start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs /\(forall p,caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation env admission_binding p ->lower<=clock p ->
forall bound,child_run admission_binding p after_check bound ->
caller_path environment_mark environment_allocation env after_check bound ->
caller_table_links bound ->caller_table_links env).

Lemma admission_from_check input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_after_check start lower ->admission_price_step start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link & Pass).
split;[exact Link|intros p Head Tail Time Live].
destruct(admission_after_price input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)
as(bound & Edge & Post & Links).
exact(Pass p Head Tail Time bound Edge Post Links).
Qed.
End Qz34df.

Module Qz34e0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6 Qz1099.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz1df9 Qz1df8 Qz1de1 Qz158.
Import Qz2d84 Qz2d86 Qz2d87 Qz1631.
Import Qz2d9f Qz1ded Qz1dec.

Import Qz2fcf Qz2fd0 Qz22e9 Qz22e7.
End Qz34e0.

Module Qz34e1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qz1de9 Qz2da1 Qz2da2 Qz1dec.
Import Qz2dac Qz1def Qz2d83.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz1393 Qz13a2 Qz118b Qz8c7 Qzd64 Qz8b7 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz8b8 Qz64 Qz159 Qz1c6.
Import Qz13a3.
Import Qz2d91 Qz1626.
Import Qz2d9b Qz2d9a.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Import Qz31fa Qz34dd Qz22e7.

Import Qz34e0 Qz13d0 Qz3ad.

Import Qz1df6.
Lemma price_child_unique {F}(p x y:state 64 F):
code p=guest_table ->child_run admission_binding p after_check x ->
child_run admission_binding p after_check y ->x=y.
Proof.
intros M A B.
assert(No:forall ls rt,Qz81.entry_call p(strlit "check_transaction")tx_args after_check ls rt ->False).
{ intros ls rt (vs & Args & Look & _).
pose proof(mapped_body p _ _ _ _ _ _ _ _ M ProofBatch0086.Qz1df6.check_decl Look)as E.
vm_compute in E;discriminate E. }
unfold admission_binding in A,B.
inversion A;subst;[exfalso;eapply No;eassumption|].
inversion B;subst;[exfalso;eapply No;eassumption|].
match goal with E:Qz81.entry_call ?st ?f ?args ?a ?ls ?rt,G:Qz81.entry_call ?st ?f ?args ?b ?ms ?sh |- _=>
destruct(call_child_deterministic _ _ _ _ _ _ _ _ _ E G)as[? ?];subst end.
congruence.
Qed.
End Qz34e1.

Module Qz34e2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6 Qz1099.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz1df9 Qz1df8 Qz1de1 Qz158.
Import Qz2d84 Qz2d86 Qz2d87 Qz1631.
Import Qz2d9f Qz1ded Qz1dec.

Import Qz2fcf Qz2fd0 Qz22e9 Qz22e7.
Theorem second_account_linked_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links p ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\caller_table_links bound /\
(forall storage,w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0086.Qz1df9.shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark environment_mark _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge environment_mark environment_allocation e s (strlit "acct") One (strlit "get_account")
[Var Local(strlit "sender")] second_account_tail eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s)) in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
assert(Here:reached output_init out(function_body guestFn_get_account) en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze50.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(caller_table_links_data p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze50.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Links)as Live.
destruct(admission_account_links input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce (caller_table_links_frame s en eq_refl Live) Q Name Run ltac:(lia))as(Lz & Cz & LinksZ).

split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(caller_table_links_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) eq_refl LinksZ)|]]].
intros storage Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee).
Qed.
End Qz34e2.

Module Qz34e3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1df8 Qz2d7b.
Import Qz2d7c Qz2d81 Qz2325 Qzd52 Qz10aa Qz158.
Import Qz2d82 Qz1df9 Qz1649 Qz1061 Qz101e Qzc14 Qz1de1 Qz1df4 Qz2310.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Local Definition edit_name (balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args (balance:bool):list(exp 64):=if balance then [Var Local(strlit "sender");Var Local(strlit "bal")] else [Var Local(strlit "sender")].
Local Definition edit_params (balance:bool):=if balance then [(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])] else [(strlit "addr",One)].
Local Definition allowed f := bool_decide(f=edit_name false) || bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control fee_primitive allowed cut=true /\
(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\
FLOOKUP guest_table(edit_name balance)=Some(edit_params balance,(sender_edit_body balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance (caller:state 64 F) args body ls rt key:
code caller=guest_table ->args=edit_args balance ->has_word caller(strlit "sender")key ->
Qz81.entry_call caller(edit_name balance)args body ls rt ->
body=sender_edit_body balance /\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C -> S (vs & A & Look & Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold has_word in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as <-|discriminate A].
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as <-;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.


Import Qz2fd0 Qz22e9 Qz34db Qz22e7.
Local Abbreviation watch:=(caller_table_links (F:=HostMemory.HostMemory)).
Theorem admission_edit_links input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->

(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->watch u ->watch v) ->

inv s ->watch s ->inv e /\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wedit Init StartW.
set(pair:=fun u=>inv u /\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Before & Last).
destruct(before_mark_clock _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr ((Lu & Cu & Eu) & Wu);split;[|exact(caller_table_links_frame u v Fr Wu)]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins environment_mark second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 edits_checked) At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia) SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner (proj1(Names _ _ Inner)) Name (conj L(conj Scan Empty)) Exec ltac:(lia) JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split;[|exact(admission_blob_links input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec Wu)]. exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split;[|exact(caller_table_links_data en z Data Dom Byte Wu)]. split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1 edits_checked) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init StartW))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.
End Qz34e3.

Module Qz34e4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qz1de9 Qz2da1 Qz2da2 Qz1dec.
Import Qz2dac Qz1def Qz2d83.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz1393 Qz13a2 Qz118b Qz8c7 Qzd64 Qz8b7 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz8b8 Qz64 Qz159 Qz1c6.
Import Qz13a3.
Import Qz2d91 Qz1626.
Import Qz2d9b Qz2d9a.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Import Qz31fa Qz34dd Qz22e7.


Import Qz2310 Qz8e9 Qz1de1 Qz34e1 Qz34e2 Qz34e3 Qz2d82.
Definition sender_edits_linked (start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->

caller_table_links s ->caller_table_links t.

Theorem admission_to_environment_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->

child_run admission_binding p after_check bound ->
caller_table_links bound ->

sender_edits_linked start lower ->caller_table_links e.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Head Tail Edge0 Links Edits.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qz2d7a.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold has_word in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0 & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

assert(E:bound0=bound)by exact(price_child_unique p bound0 bound (path_code _ _ (proj1 M) _ _ Rp) Edge Edge0).
subst bound0.
destruct(second_account_linked_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Fit Q Sb Lb Cb Links)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupStorage).
pose proof(reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & actual & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia) Floor Order (conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key).
refine(proj2(admission_edit_links input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order ltac:(intros b0 len [[_ Hi]|[-> ->]];lia) _ (conj Lq(conj Cq Eq)) Mq)).
intros balance u v r R Jv ArgName (LayEd & ScanEd & EmEd) BodyEd TimeEd EndJ WordsEd.
exact(Edits out p u v balance r bs pl rows n bo arr tx log buf c dir floor key storage
Ro Site R BoP Jv ltac:(intros en nib R0 Nib NB b0 len [[_ Hi]|[-> ->]];lia)
ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf ltac:(lia) Fit Q ArgName LayEd ScanEd Order EmEd BodyEd TimeEd).
Qed.
End Qz34e4.

Module Qz34e5.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34df Qz34bd Qz34bc Qz348f Qz34bb Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz31fa Qz34d7 Qz1623 Qz173 Qz22e7 Qz1281 Qz784 Qze0 Qz13a3.

Import Qz81 Qz34e1 Qz1df9.

Import Qz34e4.
Definition admission_block_index (start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs.
Definition admission_updates start lower:=admission_block_index start lower /\sender_edits_linked start lower.

Lemma admission_from_updates input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_updates start lower ->admission_after_check start lower.
Proof.
intros D start U P (Index & Edit) pre m env first bs pl rows n bo arr ws cells Path.
split;[exact(Index pre m env first bs pl rows n bo arr ws cells Path)|].
intros p Head Tail Time bound Edge Post Live.
exact(admission_to_environment_links input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p bound D U P Path Head Tail Edge Live Edit).
Qed.
End Qz34e5.

Module Qz34e6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz2310 Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1de1 Qz1df8 Qz2d7b.

Import Qz2fcf Qz22e9 Qz2fce Qz22e7.
Theorem admission_mutation_links input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links s ->exists mid fin,reached(sender_edit_body balance)s commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
caller_table_links mid /\
has_word mid(strlit "addr")key /\ (exists copied,has_word mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut Links.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(sender_edit_body balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(output_nibble_order input ctxt s0 k out _ en D Out (reached_trans _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(admission_account_links input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce (caller_table_links_frame s en eq_refl Links) Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(Amount:sender_amount_width b balance).
{ intros Bal x X;apply(reached_edit_amount start s balance (proj1 M) R Bal x);unfold b in X;cbn [set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(sender_edit_commit_arguments _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=heap_next h(n2w 56))in *.
assert(Ht:heap_ptr_at mid top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qze50.reached_byte_order _ _ _ _ At);symmetry;exact(Qze50.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align) ltac:(lia) Dm Be (fun a _ E=>Old a E)
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia) Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ refine(older_caller_links b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Gm h top Hp Ht
ltac:(lia) Dm Be _ (caller_table_links_frame z b eq_refl Kz)).
intros hh x Hh _ Ex;change(heap_ptr_at z hh)in Hh;unfold heap_ptr_at in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Old x Ex).
+ split.
* unfold has_word;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia) Ltx Above Empty)as Ez.
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez (fun a _ E=>Old a E)).
Qed.
End Qz34e6.

Module Qz34e7.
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
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdf0.
Import Qzdf1.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.

Import Qzd64 Qzd5e Qzd5d Qz10e4 Qz129f Qz129d Qz1e07 Qz44f Qz1281 Qz1393.

Import Qz22e7 Qz1621 Qz1620.
Import Qzdef Qz8f2.
Import Qzd57 Qzd52.
Lemma admission_journal_region bs pl rows n bo arr tx log builder:
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx log journal_bytes.
Proof. left;right;right;right;left;right;auto. Qed.
Lemma journal_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
pose proof(Apart _ _ _ _ (admission_journal_region bs pl rows n bo arr tx log builder) Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold segment_apart in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma journal_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(exists hp stop,heap_ptr_at s hp /\heap_ptr_at t stop /\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group BoLo ArrLo (hp & stop & H & P & Le) Dom Byte GB GT Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(journal_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H BoLo ArrLo I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(journal_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qz34e7.

Module Qz34e8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Import Qz118b Qz1e5c Qz1157 Qz114e Qz1180 Qz114c Qz111f Qz1136 Qz1156 Qz18.
Import Parameters.

Import Qz15c7 Qz15c8.
Import Ast.
Import Qz2d7d Qzdd3 Qz13a0 Qz3 Qz118b Qz54 Qz5 Qz81 Qze1 Qz1 Qz8d7 Qz8f2 Qz6a5 Qz2ac.

Import Qz34e7 Qz22e8 Qz22e9 Qz22e7.
Theorem admission_jset_links {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V (Fit & Cover) Run Links.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

apply(caller_table_links_frame fin t Frame).
refine(admission_set_links bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _
ltac:(intro E;discriminate E) Member Se (path_mapped _ _ _ _ M At) Te Ke Ve Fit Cover Body).
refine(journal_caller_links s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low ltac:(lia)
(ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span))))) Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
apply Write;lia.
Qed.
End Qz34e8.

Module Qz34e9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Import Qz118b Qz1e5c Qz1157 Qz114e Qz1180 Qz114c Qz111f Qz1136 Qz1156 Qz18.
Import Parameters.

Import Qz15c7 Qz15c8.
Import Ast.
Import Qz2d7d Qzdd3 Qz13a0 Qz3 Qz118b Qz54 Qz5 Qz81 Qz1 Qz8d7 Qz8f2 Qz6a5 Qz2ac.
Import Qz2d7e Qz2d7f Qzdd7 Qz679 Qz1c6 Qz8c3 Qz8c5 Qze1 Qz8f.
Import extra.

Import Qz34e8 Qz22e7 Qz22e9.
Theorem admission_write_links {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(withdrawal_write_call TransactionWrite expr out,s)=(None,t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run Links.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=table_address item)in *.
assert(Dst:eval s(writer_field TransactionWrite)=Some(ValWord tab))
by(exact(withdrawal_field_value s "ts" tx 16 tab Ts Slot)).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).

apply(caller_table_links_frame z (set_locals(locals s)z)eq_refl).
exact(admission_jset_links en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap (proj2 Slot) eq_refl eq_refl eq_refl Q Body
(caller_table_links_frame s en eq_refl Links)).
Qed.
End Qz34e9.

Module Qz34ea.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Import Qz118b Qz1e5c Qz1157 Qz114e Qz1180 Qz114c Qz111f Qz1136 Qz1156 Qz18.
Import Parameters.

Import Qz15c7 Qz15c8.
Import Ast.
Import Qz2d7d Qzdd3 Qz13a0 Qz3 Qz118b Qz54 Qz5 Qz81 Qz1 Qz8d7 Qz8f2 Qz6a5 Qz2ac.
Import Qz2d7e Qz2d7f Qzdd7 Qz679 Qz1c6 Qz8c3 Qz8c5 Qze1 Qz8f.
Import extra.
Import Qz2d80 Qz1ddc Qz1fb1 Qzd6a Qz158 Qzdd6 Qz55.
Import Qzdd1 Qzdd8 Qz67 Qz1c6 Qzf0 Qz906.

Import Qz34e9 Qz2fd0 Qz22e9 Qz22e7.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition admission_commit_invariant (s:state 64 F):=
layout s /\scan s /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell s tx 32=Word storage /\ root_known_empty s storage.
Theorem admission_sender_commit (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->admission_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
caller_table_links s ->admission_commit_invariant t /\caller_table_links t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
set(kept:=caller_table_links (F:=F)).
set(P:=fun u:state 64 F=>exists v,mapped v /\memory_globals u=memory_globals v /\memaddrs u=memaddrs v /\be u=be v /\admission_commit_invariant v /\kept v).
assert(Get:forall u,P u ->admission_commit_invariant u /\kept u).
{ intros u (v & Mv & Data & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
split;[unfold admission_commit_invariant,root_known_empty,gas_cell in *;rewrite Mem,Gl;auto 9|].
exact(caller_table_links_data v u Data Dom Byte W). }
assert(Build:forall u,mapped u ->admission_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:data_stable P).
{ intros u v Mem Gl Dom Be (x & Mx & D & B & E & Invx & W);exists x;unfold memory_globals in *;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(commit_from_journal_and_clear P key Data _ _ s t val ret M (Build s M Inv Links) Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
apply Build;[exact(mapped_preserved _ _ _ _ Write Mu)|unfold admission_commit_invariant,root_known_empty;rewrite Root;auto 8|].
exact(admission_write_links u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write W).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:empty_transaction_storage u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl) Rt))).
pose proof(destroy_storage_empty_frame u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);apply(Data u v (f_equal fst E)(f_equal snd E) D B Pu).
Qed.
Lemma admission_commit_frame (u v:state 64 F):
state_frame v=state_frame u ->admission_commit_invariant u ->admission_commit_invariant v.
Proof.
intros Frame (Lu & Cu & J & Cap & Sl & Rt);split.
- change(layout(state_frame v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(state_frame v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(state_frame v))(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell(state_frame v) tx 32=Word storage /\root_known_empty(state_frame v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem admission_sender_commit_tail (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->admission_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(commit_balance,s)=(Some(panSem.Return ret),t) ->
caller_table_links s ->admission_commit_invariant t /\caller_table_links t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
destruct(returning_sequence _ _ s t ret (eq_refl:falls_through(withdraw_call(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(withdraw_binary s u (strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (function_body guestFn_modify_state_commit) key val
(proj1 M) ltac:(vm_compute;reflexivity) Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(admission_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(admission_commit_frame s en Entry Inv) A V Body (caller_table_links_frame s en Entry Links))as(I & W).
pose proof(eq_trans(direct_return_frame _ _ _ _ End)Exit)as Last.
split;[exact(admission_commit_frame fin t Last I)|].
exact(caller_table_links_frame fin t Last W).
Qed.
End SenderCommit.
End Qz34ea.

Module Qz34eb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz2310 Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1de1 Qz1df8 Qz2d7b.
Import Qz2d7c Qz2d81 Qz2325 Qzd52 Qz10aa Qz158.

Import Qz34e4 Qz34e6 Qz34ea Qz22e9 Qz22e7.
Theorem admission_sender_edits input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
sender_edits_linked start lower.
Proof.
intros D start U P out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut Links.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(admission_mutation_links input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Run Cut Links)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & Words & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(admission_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Q (conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero))))) A V Commit Words)
as(Ifin & W).

exact(caller_table_links_frame fin t Exit W).
Qed.
End Qz34eb.

Module Qz34ec.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34e5 Qz34bd Qz34bc Qz348f Qz34bb Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz31fa Qz34d7 Qz1623 Qz173 Qz22e7 Qz1281 Qz784 Qze0 Qz13a3.

Import Qz81 Qz34e1 Qz1df9.

Import Qz34e4.

Import Qz34eb.
End Qz34ec.

Module Qz34ed.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34e5 Qz34bd Qz34bc Qz348f Qz34bb Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz31fa Qz34d7 Qz1623 Qz173 Qz22e7 Qz1281 Qz784 Qze0 Qz13a3.

Import Qz81 Qz34e1 Qz1df9.

Import Qz34e4.

Import Qz34eb.

Import Qz31b Qz34ec Qz1615 Qz1393.
End Qz34ed.

Module Qz34ee.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fbc Qz2f9f Qz1f0 Qz21e5 Qz1454 Qz24e7 Qz1ef3 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34e5 Qz34bd Qz34bc Qz348f Qz34bb Qz2d78 Qz2d0f Qz1fe5 Qze3 Qz2499 Qz2e92 Qz2e93.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz31fa Qz34d7 Qz1623 Qz173 Qz22e7 Qz1281 Qz784 Qze0 Qz13a3.

Import Qz81 Qz34e1 Qz1df9.

Import Qz34e4.

Import Qz34eb.

Import Qz31b Qz34ec Qz1615 Qz1393.
Import Qz34ed.
End Qz34ee.

Module Qz34ef.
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
Import Qz2f01 Qz2ef1 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fe5 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz2499 Qz21e5 Qz44f Qzcc2 Qz174c Qz34bd Qz174a Qz2df0 Qz1454 Qz24e7 Qz8ad Qz19fb Qz1768 Qz5d5 Qz82c Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1050 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz2f7e Qzd2a Qz1fc3 Qz1e Qz2332 Qz1ff3 Qz208 Qz2f03 Qz2f0b Qz2f1c Qz34ee Qz2e91 Qz2e92 Qz2e93 Qz176f Qz173 Qz1631.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz34ef.

Module Qz34f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qz174f Qzcb8 Qz1 Qz44f Qzc14 Qz174b Qz174c Qz3b8 Qz4f9 Qz18 Qz4a6 Qz1e17 Qz382 Qze1 Qz81 Qz2e3e Qzf7 Qz5 Qzd2a Qz1010 Qzbb4 Qz173 Qz1615 Qz1400 Qz1631 Qz1fe3.
Import Qz1e Qzd4.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition beacon_to_input_table:=spine_route transaction_pointer_mark beacon_call_site.
Local Example pointer_after_beacon:unique_route beacon_to_input_table transaction_pointer_mark beacon_call_site payload_pointer_decl /\
preserved_slot_route(strlit "pl")beacon_to_input_table beacon_call_site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem installed_payload_matches_beacon {F}(start b:state 64 F)pl table count payload:
mapped start ->reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
installed_input_array start table count payload ->payload=pl.
Proof.
intros M R Pl (t & bs & At & Cell & _).
destruct pointer_after_beacon as[Origin Slot].
destruct(recover_route _ _ _ _ _ _ Origin (proj1 M) At)as(other & Hit & Path).
pose proof(unique_beacon_call_state start other b (proj1 M) Hit R)as ->.
unfold has_word in Cell,Pl.
rewrite(preserved_lexical_slot _ _ _ _ _ _ _ Origin Slot (path_code _ _ (proj1 M) _ _ R) Path),Pl in Cell.
now injection Cell.
Qed.
End Qz34f0.

Module Qz34f1.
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
Import Qzd64 Qz121e Qzd4 Qz17c Qz1edc Qz1674 Qz19cc Qz4a Qzd52 Qzdcb Qz1ba Qz1df3 Qz3212 Qz11ae Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Lemma price_journal_keep {F}(en z:state 64 F) result:
code en=guest_table ->evaluate(blob_price_body,en)=(result,z) ->
FLOOKUP(globals z)journal_key=FLOOKUP(globals en)journal_key /\
FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr").
Proof.
assert(Ok:writer_keys_ok price_member [journal_key;strlit "heap_ptr"] blob_price_body=true)
by(vm_compute;reflexivity).
intros C Run;unfold writer_keys_ok in Ok;cbn[List.forallb]in Ok.
apply Bool.andb_true_iff in Ok as(A & Rest);apply Bool.andb_true_iff in Rest as(B & _).
apply Bool.andb_true_iff in A as(Cl & Sf);apply Bool.andb_true_iff in B as(Cb & Sb).
split;[exact(run_keeps_key _ _ Cl(blob_price_body,en) C Sf _ _ Run)
|exact(run_keeps_key _ _ Cb(blob_price_body,en) C Sb _ _ Run)].
Qed.
Local Opaque evaluate guestAst guest_table.

Lemma admission_owner_high {F}(e site:state 64 F)bs pl rows count bo arr tx log builder:
active_block_transaction_tables e bs pl rows count bo arr tx log builder ->
caller_table_links e ->w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n bs<=w2n a ->memory site a=memory e a) ->
owner_journal e tx log ->owner_journal site tx log.
Proof.
intros (hp & _ & _ & Ptr & _ & _ & _ & Bound & Bs & Ts & _) Links Low Below Key Hp D B Mem
(Old & n & Count & Room & Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Last:heap_ptr_at site hp)by(unfold heap_ptr_at;rewrite Hp;exact Ptr).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a)by auto.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(owner_hist_keep_c e site tx log hp n hp n Ptr Count (N.le_refl _) Old Last (N.le_refl _) Next D B _ Cells _).
+ intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & H).
pose proof(reusable_segment_above_address e hp r b len (proj1 T) Seg)as Min.
assert(Floor:w2n tx+72<=w2n(table_address r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields (Build_record_table 16 20 24 32) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 48 32 32 8) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 64 52 56 8) _ ltac:(cbn[tx_rows List.In];tauto) S). }
unfold contained_word in In;apply Keep;lia.
+ intros i off Lt H;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz34f1.

Module Qz34f2.
Import Qz32a Qz8e9 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz34db Qz34e3 Qz22e9 Qz2fd0 Qz4f5 Qz105f Qz1649 Qz121e Qz1c3 Qz101e Qz1623 Qz118b Qzd4 Qz1 Qz158 Qz450 Qz784 Qz44f Qzfc Qz23 Qzc7c Qz31b Qzd52 Qz1454 Qze0 Qz18 Qz15c7 Qz1df4 Qz1ddc Qz2d82 Qz1df9 Qz1de1 Qz13a0 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz34f1 Qz3212 Qz1061 Qze3 Qz5 Qz670 Qz2310 Qz2325 Qz1010 Qz1e Qz8f2 Qz173 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Local Abbreviation edit_name:=Qz34e3.edit_name.
Local Abbreviation allowed:=Qz34e3.allowed.
Local Abbreviation edits_checked:=Qz34e3.edits_checked.
Local Abbreviation edits_bound:=Qz34e3.edits_bound.

Definition fee_links {F} tx log (s:state 64 F):=caller_table_links s /\owner_journal s tx log.

Theorem admission_edit_tracked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
(forall u v rv,reached admission_binding price blob_price_body u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(blob_price_body,u)=(Some(panSem.Return rv),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->
forall b len a,regions b len ->contained_word b len a ->memory v a=memory u a) ->

w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->fee_links tx log u ->fee_links tx log v) ->

inv s ->fee_links tx log s ->inv e /\fee_links tx log e /\
(forall b len a,regions b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory e a=memory s a).
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Workspace Blob LowJ EndJ0 Wedit Init StartW.
set(kept:=fun u:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory u a=memory s a).
set(pair:=fun u=>inv u /\fee_links tx log u /\kept u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Before & Last).
destruct(before_mark_clock _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr ((Lu & Cu & Eu) & Wu & Prior);split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal memory Fr:memory v=memory u);exact(Prior b len a Reg InA Gap)];split;[exact(caller_table_links_frame u v Fr (proj1 Wu))|
refine(admission_owner_high u v bs pl rows n bo arr tx log _ (proj1 Lu) (proj1 Wu) LowJ EndJ0 _ _ _ _ _ (proj2 Wu));
try intros;rewrite ?(f_equal globals Fr:globals v=globals u),?(f_equal memory Fr:memory v=memory u);
try reflexivity;[exact(f_equal memaddrs Fr)|exact(f_equal be Fr)]]]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins environment_mark second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu & Prior).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 edits_checked) At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) Workspace SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|split;[|intros b len a Reg InA Gap;exact(eq_trans(Words b len a Reg InA Gap)(Prior b len a Reg InA Gap))];exact(Wedit balance en z val Inner (proj1(Names _ _ Inner)) Name (conj L(conj Scan Empty)) Exec ltac:(lia) JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(price_journal_keep en z _ (proj1 Me) Exec)as(Key & Hp).
split;[|split;[|intros b len a Reg InA Gap;exact(eq_trans(Blob en z val Inner L Scan Exec High b len a Reg InA)(Prior b len a Reg InA Gap))];split;[exact(admission_blob_links input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec (proj1 Wu))|
exact(admission_owner_high en z bs pl rows n bo arr tx log _ (proj1 L) (proj1 Wu) LowJ EndJ0 Key Hp Dom Byte High (proj2 Wu))]]. exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
pose proof(f_equal snd Data:globals z=globals en)as Gl.
split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal fst Data:memory z=memory en);exact(Prior b len a Reg InA Gap)];split;[exact(caller_table_links_data en z Data Dom Byte (proj1 Wu))|
exact(admission_owner_high en z bs pl rows n bo arr tx log _ (proj1 L) (proj1 Wu) LowJ EndJ0
ltac:(rewrite Gl;reflexivity) ltac:(rewrite Gl;reflexivity) Dom Byte
ltac:(intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity) (proj2 Wu))]]. split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1 edits_checked) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init (conj StartW (fun _ _ _ _ _ _=>eq_refl))))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.

Theorem admission_edit_journal input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->

w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->fee_links tx log u ->fee_links tx log v) ->

inv s ->fee_links tx log s ->inv e /\fee_links tx log e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR LowJ EndJ0 Wedit Init StartW.
destruct(admission_edit_tracked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(intros en nib At Nib NB b len O;specialize(FloorR b len O);lia)
ltac:(intros u v rv At Layout Scan Run High b len a O CellA;apply High;specialize(FloorR b len O);unfold contained_word in CellA;lia)
LowJ EndJ0 Wedit Init StartW)as(Result & Links & _).
exact(conj Result Links).
Qed.
End Qz34f2.

Module Qz34f3.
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
Import Qz2e9 Qz17c Qz318 Qz19cc Qz1995 Qzfc Qzd52 Qz1ba Qz1551 Qz4f9 Qze78 Qz1df9 Qz13a3 Qz8c7 Qz81 Qz3212 Qz154a Qz5 Qz1522 Qz6a5 Qz159 Qzfe5 Qz8c5 Qzae5 Qz22e7.
Open Scope N_scope.

Local Definition before_fees (p:prog 64):=match p with
| Seq Skip (Dec k _ _ _) => bool_decide(k=strlit "blob_gas_fee")
| _=>false end.
Local Definition pre_fees:=before_mark before_fees(transaction_after_fresh false).
Local Definition fee_calls:=Eval vm_compute in fwd_iter 28(Qze78.callees pre_fees).
Local Definition fee_member f:=List.existsb(fun g=>bool_decide(f=g))fee_calls.
Lemma fee_journal_check:
List.forallb(Qz17c.entry_ok journal_key fee_member)(functions guestAst)=true /\
keeps_key journal_key fee_member pre_fees=true /\
List.forallb(excluded_entry before_fees outside_transaction_entry)(functions guestAst)=true /\
checked_spine before_fees outside_transaction_entry(transaction_after_fresh false)=true /\
before_fees second_account_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Theorem admission_zero_journal {F}(pre mid q:state 64 F):
code pre=guest_table ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
reached(transaction_after_fresh false)mid second_account_tail q ->
FLOOKUP(globals q)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run To.
pose proof(child_code _ _ _ _ C (seq_right_run _ Skip _ _ Run))as Cm.
destruct fee_journal_check as(Closed & Rule & Ex & Check & Mark).
pose proof(spine_caller_path _ _ Ex _ Check _ _ _ Cm To Mark)as Way.
destruct(before_mark_state _ _ _ _ _ Way)as(t & Ev & E).
rewrite <-(f_equal snd E:globals t=globals q).
exact(eq_trans(run_keeps_key _ _ Closed (pre_fees,mid) Cm Rule _ t Ev)
(fresh_discard_resets_count pre mid C Run)).
Qed.

Lemma admission_owner_seed {F}(pre mid q:state 64 F)bs tx log:
code pre=guest_table ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
reached(transaction_after_fresh false)mid second_account_tail q ->
FLOOKUP(globals q)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals q)(strlit "ts")=Some(ValWord tx) ->
w2n log+journal_bytes<=w2n tx ->caller_table_links q ->owner_journal q tx log.
Proof.
intros C Run To Bs Ts End Links.
pose proof(admission_zero_journal pre mid q C Run To)as Zero.
destruct(Links bs tx Bs Ts)as(Floor & Linked & _).
split.
- intros hp count Ptr Name off I;rewrite Zero in Name;injection Name as <-.
assert(Spec:exists r,List.In r tx_rows /\record_offset r=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)
|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];
split;try reflexivity;cbn[tx_rows List.In];tauto. }
destruct Spec as(spec & Member & <-).
destruct(Linked spec Member)as(h & r & H & Slot & Ready).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Floor spec _ Member Slot)as Low.
exists r;exact(conj Slot(conj Ready(conj(journal_before_linked_row q hp log r Ready ltac:(lia))
(retained_keys_empty q log hp r)))).
- exists(n2w 0);exact(conj Zero(conj(N.le_0_l _)(journal_targets_empty q log _))).
Qed.
End Qz34f3.

Module Qz34f4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qz34e1 Qz31fa Qz34e2 Qzfda Qz1c3 Qzd54 Qz1623 Qz118b Qz3 Qz17c Qz1 Qz450 Qz784 Qz44f Qz2d9a Qz32a Qz23 Qz31b Qz6ad Qzd52 Qz876 Qze0 Qz18 Qz8e9 Qz15c7 Qz2d90 Qz2d9b Qz1dde Qz15e6 Qz2d7a Qz1de9 Qz1de1 Qz10aa Qz13a0 Qz5d5 Qz2da1 Qz13a3 Qze1 Qz8c7 Qz81 Qz34f2 Qz34f3 Qze3 Qz5 Qz670 Qz2310 Qz2325 Qz1e Qz8f2 Qz173 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Definition sender_edits_journal (start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->

w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n bo ->
fee_links tx log s ->fee_links tx log t.

Theorem admission_to_environment_journal input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->

child_run admission_binding p after_check bound ->
caller_table_links bound ->

sender_edits_journal start lower ->forall tx log,
FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->fee_links tx log e.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Head Tail Edge0 Links Edits.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qz2d7a.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold has_word in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0 & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

assert(E:bound0=bound)by exact(price_child_unique p bound0 bound (path_code _ _ (proj1 M) _ _ Rp) Edge Edge0).
subst bound0.
destruct(second_account_linked_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Fit Q Sb Lb Cb Links)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupStorage).
pose proof(reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & actual & ScratchEnd & LogEnd & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia) Floor Order (conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_ & _ & _ & _ & _ & _ & _ & _ & Bq & Tq & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ q bs scratch D Ro
(reached_trans _ _ _ _ _ _ Site Second) Bq (proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(admission_owner_seed pre m q bs tx log PreCode Fresh
(reached_trans _ _ _ _ _ _ A Second) Bq Tq ltac:(lia) Mq)as Old.
assert(StepEdit:forall balance u v r,reached admission_binding p(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
(ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage u) ->
evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->
fee_links tx log u ->fee_links tx log v).
{ intros balance u v r R Jv ArgName (LayEd & ScanEd & EmEd) BodyEd TimeEd EndJ WordsEd.
exact(Edits out p u v balance r bs pl rows n bo arr tx log buf c dir floor key storage
Ro Site R BoP Jv ltac:(intros en nib R0 Nib NB b0 len [[_ Hi]|[-> ->]];lia)
ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf ltac:(lia) Fit Q ArgName LayEd ScanEd Order EmEd BodyEd TimeEd ltac:(lia) LogEnd).
}
destruct(admission_edit_journal input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order ltac:(intros b0 len [[_ Hi]|[-> ->]];lia) ltac:(lia) ltac:(lia) StepEdit (conj Lq(conj Cq Eq)) (conj Mq Old))
as((((_ & _ & _ & _ & _ & _ & _ & _ & _ & Te & _) & _) & _) & FinalLinks).
intros tx0 log0 T0 J1.
rewrite Te in T0;injection T0 as <-.
rewrite (proj1(Names _ _ (cut_path_reaches _ _ _ _ _ Tail)))in J1;injection J1 as <-.
exact FinalLinks.
Qed.
End Qz34f4.

Module Qz34f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz662 Qz6aa Qz8b7 Qz118b Qzd4 Qz3 Qz1 Qz1674 Qz4a Qzd5e Qz1695 Qzd52 Qzdcb Qz1ba Qz1842 Qz18 Qzc0c Qz15c7 Qz2786 Qzd5d ProtectedGlobal Qzed2 Qz3212 Qze97 Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz1694 Qz10e4 Qz22e7 Qzd6f.
Import Qzef0 Qzc06 Qz153e Qz154a Qzeed.
Open Scope N_scope.
Lemma key_region_after_insertion {F}(s:state 64 F)hp row key next arrays:
w2n hp<=w2n(array_keys arrays) ->journal_key_region hp row key ->truncate_row s next (replace_arrays row arrays) ->w2n hp<=w2n next ->
journal_key_region next(replace_arrays row arrays)key.
Proof.
intros Start (stop & Ak & Az & End & Top & Apart)((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Grow.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
exists stop;refine(conj Ak(conj Az(conj End(conj (N.le_trans _ _ _ Top Grow) _)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact(N.le_trans _ _ _ Top Start).
- left;cbn[replace_arrays table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[replace_arrays table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma admission_set_history (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros Layout;pose proof(proj1 Layout)as Active;destruct Layout as((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart).
intros Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:reusable_instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(fresh_instance_is_reusable s hp r R)|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,query_words key(record_key_size row)a ->exists b len,combined b len /\contained_word b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:truncate_row s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(reusable_address_unique s hp hp item br Ready (proj1 Rb));
pose proof(proj2 Sb);change(gas_cell s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r Ready (proj1 Tr));congruence).
now subst item. }
destruct(linked_ordered_insertion s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,combined b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).

intros (Hist & num & Count & Room & Targets).
assert(Check:globals_check journal_key (routine_keeps_global journal_key 16) (function_body guestFn_htab_set)=true)
by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ Check s t _ (proj1 M) Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off FitO;unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Log:combined log journal_bytes)by(left;left;right;right;right;left;right;auto).
destruct(Range _ _ Log)as(_ & _ & LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt FitO.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(W _ _ _ Log);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold heap_ptr_at in H0,P;rewrite P in H0;injection H0 as <-.
rewrite Ct in C0;injection C0 as <-.
destruct(Hist hp num H Count off I)as(r & S & Tr & Away & Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->
gas_cell t(journal_slot log i)o=gas_cell s(journal_slot log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(table_address item=table_address r))eqn:Match.
+ apply bool_decide_spec in Match.
assert(E:r=item)by(exact(reusable_address_unique s hp hp r item (proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(replace_arrays item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
* intros b len b' len' [-> ->] Seg;apply(proj2(proj1 Kept (replace_arrays item a) ltac:(apply in_elt))
_ _ _ _ Log Seg).
* refine(retained_keys_transport s t log(w2n num)(w2n num)hp stop item(replace_arrays item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(journal_key_region_grow hp item ky stop Region (proj1 Span)).
-- exact(key_region_after_insertion t hp item ky stop a Fresh Region New (proj1 Span)).
+ assert(Ne:table_address item<>table_address r)by(intro E;assert(Bb:bool_decide(table_address item=table_address r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(retained_keys_transport s t log(w2n num)(w2n num)hp stop r r
(N.le_refl _)eq_refl KeyFrame (fun k R=>journal_key_region_grow hp r k stop R (proj1 Span)) Saved))].
apply(widen_truncate_row t hp stop r (proj1 Span));apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec & Mem & Eq).
destruct(row_binding_member s tx _ fresh spec Tx Mem)as(xs & q & ys & E & ((_ & Gq) & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(gas_cell s tx(record_offset spec)=Word(table_address q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(fresh_instance_is_reusable s hp q(proj1(proj1 Group q InQ))));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb & ky & val & Cell & K0 & V0 & off & I & D & Sl).
exists tb,ky,val;rewrite !Record by (clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End OrdinaryMarks.
End Qz34f5.

Module Qz34f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz8c3 Qz22e9 Qz8d7 Qz6aa Qz8b7 Qz118b Qzd4 Qz3 Qz1 Qz8d5 Qzd5e Qz1ba Qz1551 Qz184 Qz18 Qz15c7 Qz13a0 Qz13b7 Qzd5d Qz81 Qz54 Qz34f2 Qz3212 Qz34f5 Qz154a Qz5 Qz670 Qzc08 Qz8f2 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma admission_journal_frame {F}(s t:state 64 F)tx log:
state_frame t=state_frame s ->owner_journal s tx log ->owner_journal t tx log.
Proof.
intros Frame (Old & n & Count & Room & Target).
split.
- intros h c H C off I.
change(heap_ptr_at(state_frame t)h)in H.
change(FLOOKUP(globals(state_frame t))journal_key=Some(ValWord c))in C.
rewrite Frame in H,C.
destruct(Old h c H C off I)as(r & Sl & Ready & Apart & Keys).
exists r;split;[change(gas_cell(state_frame t)tx off=Word(table_address r));rewrite Frame;exact Sl|].
refine(conj (truncate_row_frame s t h r Frame Ready)(conj Apart _)).
change(retained_journal_keys(state_frame t)log(w2n c)h r);rewrite Frame;exact Keys.
- exists n;split;[rewrite (f_equal globals Frame:globals t=globals s);exact Count|].
split;[exact Room|].
change(journal_targets(state_frame t)log(w2n n)(fun tab _=>exists off,List.In off[16;48;64] /\leaf_table_slot(state_frame t)tx off tab)).
rewrite Frame;exact Target.
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Lemma journal_record_mark (s t:state 64 F) addr ret :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros M Layout Links Addr [Fit Query] Run Old.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
apply(admission_journal_frame fin t tx log Exit).
exact(admission_set_history bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L Le (fun _=>eq_refl) In SlotE Me T K V Fit Query Body (admission_journal_frame s ent tx log En Old)).
Qed.
Lemma journal_transaction_mark (s t:state 64 F) addr :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros M Layout Links Addr [Fit Query] Run Old.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
apply(admission_journal_frame fin t tx log Exit).
exact(admission_set_history bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L Le (ltac:(intro E;discriminate E)) In SlotE Me T K V Fit Query Body (admission_journal_frame s ent tx log En Old)).
Qed.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Local Abbreviation owns_words s t := (forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a).

Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Theorem journal_optional_links (s t:state 64 F) addr rv :
mapped s ->Lyt s ->scan s ->fee_links tx log s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Lyt u ->scan u ->fee_links tx log u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
Lyt v /\scan v /\fee_links tx log v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
Lyt t /\scan t /\fee_links tx log t.
Proof.
intros M L C Links Q Addr Witness Run.
refine(owned_catalog_optional_observer extra (fun u=>Lyt u /\scan u /\fee_links tx log u)
_ _ _ s t addr rv M (conj L(conj C Links)) Q Addr _ Run).
- intros u v Frame (Lu & Cu & W);split.
+ change(Lyt(state_frame v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(caller_table_links_frame u v Frame (proj1 W))(admission_journal_frame u v tx log Frame (proj2 W))).
- intros u v key Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_transaction_mark bs pl rows count bo arr tx log buf extra u v key Mu Lu (proj1 W) K Covered Mark)(journal_transaction_mark u v key Mu Lu (proj1 W) K Covered Mark (proj2 W))))).
- intros u v key r Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_record_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_record_mark bs pl rows count bo arr tx log buf extra u v key r Mu Lu (proj1 W) K Covered Mark)(journal_record_mark u v key r Mu Lu (proj1 W) K Covered Mark (proj2 W))))).
- intros u v r Here (Lu & Cu & W) Body Time;exact(Witness u v r Here Lu Cu W Body Time).
Qed.
End OrdinaryMarks.
End Qz34f6.

Module Qz34f7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz22e9 Qz2fd0 Qz34e9 Qz1c6 Qz118b Qzd4 Qz3 Qzdd1 Qz1 Qzd6a Qz158 Qzd52 Qz18 Qz15c7 Qz1ddc Qz2d80 Qz13a0 Qz54 Qz55 Qz34f2 Qz34f1 Qz3212 Qz34f6 Qz906 Qzdd6 Qz8f2 Qz6a5 Qzd60 Qz8c5 Qz1fb1 Qzdd8 Qzdd7 Qzf0.
Open Scope N_scope.
Import Parameters.

Import Ast.
Import extra.
Definition admission_write_history {F}:=
forall (s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value,
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(withdrawal_write_call TransactionWrite expr out,s)=(None,t) ->

fee_links tx log s ->owner_journal t tx log.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Hypothesis Writer:admission_write_history (F:=F).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition history_commit_invariant (s:state 64 F):=
layout s /\scan s /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell s tx 32=Word storage /\ root_known_empty s storage.
Theorem history_sender_commit (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->history_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->history_commit_invariant t /\fee_links tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
set(kept:=fee_links (F:=F) tx log).
set(P:=fun u:state 64 F=>exists v,mapped v /\memory_globals u=memory_globals v /\memaddrs u=memaddrs v /\be u=be v /\history_commit_invariant v /\kept v).
assert(Get:forall u,P u ->history_commit_invariant u /\kept u).
{ intros u (v & Mv & Data & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
split;[unfold history_commit_invariant,root_known_empty,gas_cell in *;rewrite Mem,Gl;auto 9|].
split;[exact(caller_table_links_data v u Data Dom Byte (proj1 W))|].
exact(admission_owner_high v u bs pl rows n bo arr tx log _ (proj1 Lv) (proj1 W) ltac:(lia) ltac:(lia)
ltac:(rewrite Gl;reflexivity) ltac:(rewrite Gl;reflexivity) Dom Byte ltac:(intros;rewrite Mem;reflexivity) (proj2 W)). }
assert(Build:forall u,mapped u ->history_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:data_stable P).
{ intros u v Mem Gl Dom Be (x & Mx & D & B & E & Invx & W);exists x;unfold memory_globals in *;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(commit_from_journal_and_clear P key Data _ _ s t val ret M (Build s M Inv Links) Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
apply Build;[exact(mapped_preserved _ _ _ _ Write Mu)|unfold history_commit_invariant,root_known_empty;rewrite Root;auto 8|].
split;[exact(admission_write_links u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write (proj1 W))|].
exact(Writer u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write W).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:empty_transaction_storage u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl) Rt))).
pose proof(destroy_storage_empty_frame u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);apply(Data u v (f_equal fst E)(f_equal snd E) D B Pu).
Qed.
Lemma history_commit_frame (u v:state 64 F):
state_frame v=state_frame u ->history_commit_invariant u ->history_commit_invariant v.
Proof.
intros Frame (Lu & Cu & J & Cap & Sl & Rt);split.
- change(layout(state_frame v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(state_frame v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(state_frame v))(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell(state_frame v) tx 32=Word storage /\root_known_empty(state_frame v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem history_sender_commit_tail (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->history_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(commit_balance,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->history_commit_invariant t /\fee_links tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
destruct(returning_sequence _ _ s t ret (eq_refl:falls_through(withdraw_call(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(withdraw_binary s u (strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (function_body guestFn_modify_state_commit) key val
(proj1 M) ltac:(vm_compute;reflexivity) Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(history_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(history_commit_frame s en Entry Inv) A V Body (conj(caller_table_links_frame s en Entry (proj1 Links))(admission_journal_frame s en tx log Entry (proj2 Links))))as(I & W).
pose proof(eq_trans(direct_return_frame _ _ _ _ End)Exit)as Last.
split;[exact(history_commit_frame fin t Last I)|].
exact(conj(caller_table_links_frame fin t Last (proj1 W))(admission_journal_frame fin t tx log Last (proj2 W))).
Qed.
End SenderCommit.
End Qz34f7.

Module Qz34f8.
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
Import Qzd64 Qzd4 Qz1edc Qz1674 Qz4a Qzd52 Qzdcb Qz1ba Qz3212 Qz11ae Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.

Lemma admission_owner_older {F}(e site:state 64 F)bs pl rows count bo arr tx log builder hp top:
active_block_transaction_tables e bs pl rows count bo arr tx log builder ->
caller_table_links e ->w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a) ->
owner_journal e tx log ->owner_journal site tx log.
Proof.
intros (h & _ & _ & Ptr & _ & _ & _ & Bound & Bs & Ts & _) Links Low Below Key H Last Grow D B Keep
(Old & n & Count & Room & Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as Eq;subst h.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
+ intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
pose proof(reusable_segment_above_address e hp r b len (proj1 T) Seg)as Min.
assert(Floor:w2n tx+72<=w2n(table_address r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields (Build_record_table 16 20 24 32) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 48 32 32 8) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 64 52 56 8) _ ltac:(cbn[tx_rows List.In];tauto) S). }
unfold contained_word in In;apply Keep;lia.
+ intros i off Lt Fit;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz34f8.

Module Qz34f9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1194 Qz2fcf Qz22e9 Qz2fce Qz2ef Qz1c3 Qz8b7 Qz118b Qz3 Qzdd1 Qz1 Qz44f Qze50 Qz23 Qzd52 Qz18 Qz8e9 Qz15c7 Qz1df8 Qz15c8 Qz1de1 Qz1099 Qz13a0 Qz2ac Qz5d5 Qz81 Qz2311 Qz54 Qz34f2 Qz34f1 Qz34f8 Qz3212 Qzbfc Qze3 Qz5 Qz2310 Qz2d7b Qz1e Qz8f2 Qz159 Qz173 Qz22e7 Qz4f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Definition sender_lookup_journal (start:state 64 HostMemory.HostMemory) lower:=
forall s t bs pl rows n bo arr tx log buf cell directory floor (extra:word 64->N->Prop) nib addr rv,
reached Qz1e.entry_call start (function_body guestFn_get_account) s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owner_journal s tx log ->owner_journal t tx log.

Theorem admission_mutation_journal input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_lookup_journal start lower ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log s ->exists mid fin,reached(sender_edit_body balance)s commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
fee_links tx log mid /\
has_word mid(strlit "addr")key /\ (exists copied,has_word mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut Getter LowJ HighJ (Links & J0).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(sender_edit_body balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(output_nibble_order input ctxt s0 k out _ en D Out (reached_trans _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(admission_account_links input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce (caller_table_links_frame s en eq_refl Links) Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(Je:owner_journal en tx log).
{ exact(admission_owner_high s en bs pl rows n bo arr tx log _ (proj1 Layout) Links ltac:(lia) HighJ
eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl) J0). }
pose proof(Getter en z bs pl rows n bo arr tx log buf cell dir floor regions nib key value
(reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce (caller_table_links_frame s en eq_refl Links) Q Name Get ltac:(lia)
LowJ HighJ Je)as Jz.
assert(Amount:sender_amount_width b balance).
{ intros Bal x X;apply(reached_edit_amount start s balance (proj1 M) R Bal x);unfold b in X;cbn [set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(sender_edit_commit_arguments _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=heap_next h(n2w 56))in *.
assert(Ht:heap_ptr_at mid top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qze50.reached_byte_order _ _ _ _ At);symmetry;exact(Qze50.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align) ltac:(lia) Dm Be (fun a _ E=>Old a E)
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia) Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ split;[|refine(admission_owner_older z mid bs pl rows n bo arr tx log _ h top Group Kz ltac:(lia) HighJ
_ Hp Ht ltac:(lia) Dm Be (fun a _ E=>Old a E) Jz);
rewrite G,FLOOKUP_UPDATE;reflexivity].
refine(older_caller_links b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Gm h top Hp Ht
ltac:(lia) Dm Be _ (caller_table_links_frame z b eq_refl Kz)).
intros hh x Hh _ Ex;change(heap_ptr_at z hh)in Hh;unfold heap_ptr_at in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Old x Ex).
+ split.
* unfold has_word;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia) Ltx Above Empty)as Ez.
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez (fun a _ E=>Old a E)).
Qed.
End Qz34f9.

Module Qz34fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz2fce Qz8d7 Qz8b7 Qz118b Qz117f Qz1180 Qz1182 Qz3 Qz17c Qz1 Qz44f Qz23 Qzd52 Qz1ba Qz18 Qz8e9 Qz15c7 Qz15c8 Qz13a0 Qz2ac Qz5d5 Qze1 Qz81 Qz34f2 Qz34f8 Qz34f6 Qze3 Qz5 Qz1e Qz8f2 Qz6a5 Qz159 Qzde2 Qzcee Qzd14 Qzab6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem admission_witness_history input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
(fee_links tx log en ->fee_links tx log last).
Proof.
intros D start At Nib NB SB NF SF EF U P (G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Run Cut LowJ EndJ.
set(builder:=BuilderKeyBuffer buf)in *.
pose proof G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len R);lia)
Run Cut)as(next & Grow & Out & Tables & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

split.
- exact(ordinary_mark_layout_older en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart)) Group (proj1 Dir)(proj1 Out) Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj (N.le_trans _ _ _ Bound Grow) Regions)))))|].
intros (Links & OldJournal);split.
2:{ assert(Check:List.forallb(Qz17c.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
exact(admission_owner_older en last bs pl rows n bo arr tx log builder hp next G Links LowJ EndJ
(run_keeps_key _ _ (proj1 Check)(after_block_read,en) C (proj2 Check) _ _ Run) (proj1 Dir)(proj1 Out) Grow Dom Byte Old OldJournal). }
refine(older_caller_links en last bs pl rows n bo arr tx log builder G Group hp next (proj1 Dir)(proj1 Out) Grow Dom Byte _ Links).
intros h0 x Ph;unfold heap_ptr_at in Ph;rewrite(proj1 Dir)in Ph;injection Ph as <-;exact(Old x).
Qed.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem admission_optional_history input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->fee_links tx log s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
fee_links tx log t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C LowJ EndJ Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(journal_optional_links bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
destruct(admission_witness_history input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia) LowJ EndJ)as(Lv & Cv & W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End Qz34fa.

Module Qz34fb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1194 Qz22e9 Qz1c6 Qz118b Qz3 Qz17c Qz1 Qz450 Qz23 Qz1ba Qz18 Qz15c7 Qz2ac Qz64 Qze1 Qz81 Qz54 Qz34f8 Qz34f9 Qz34f6 Qz34fa Qzbfc Qz906 Qz5 Qzab5 Qz1e Qz109b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Local Abbreviation account := (function_body guestFn_get_account).

Theorem sender_lookup_history input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
sender_lookup_journal (set_clock k s0) lower.
Proof.
intros D s t bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv
At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut LowJ EndJ Old.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog (F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E [W S];split;[change(Layout(state_frame v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite get_account_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl (conj LayoutS C))as(Le & Ce).
destruct(admission_optional_history input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce ltac:(lia) EndJ (conj (caller_table_links_frame s en eq_refl Links) (admission_journal_frame s en tx log eq_refl Old)) Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
pose proof(caller_table_links_frame z b eq_refl (proj1 Saved))as LbLinks.
pose proof(admission_journal_frame z b tx log eq_refl (proj2 Saved))as Jb.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
apply(admission_journal_frame mid t tx log Result).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Jb].
assert(E:reached Qz1e.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
assert(Check:List.forallb(Qz17c.entry_ok journal_key empty_account_family)(functions guestAst)=true /\
keeps_key journal_key empty_account_family empty_sender_call=true)by(vm_compute;split;reflexivity).
exact(admission_owner_older b mid bs pl rows n bo arr tx log _ hp top Group LbLinks ltac:(lia) EndJ
(run_keeps_key _ _ (proj1 Check)(empty_sender_call,b) (path_code _ _ (proj1 M) _ _ E) (proj2 Check) _ _ Call)
Hp Top (proj1 Span) Dom Byte (fun a _ H=>Keep a H) Jb).
Qed.
End Qz34fb.

Module Qz34fc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qz450 Qz23 Qz31b Qz18 Qz10aa Qz2ac Qz5d5 Qz34f7 Qz34f4 Qz34fb Qz34f9 Qz34f6 Qze3 Qz5 Qz2325 Qz1e.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Theorem sender_edits_from_writes input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_write_history (F:=HostMemory.HostMemory) ->sender_edits_journal start lower.
Proof.
intros D start U P Writer out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut LoJ EndJ Links.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(admission_mutation_journal input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Run Cut (sender_lookup_history input ctxt s0 k lower D) LoJ ltac:(lia) Links)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & Words & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(history_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage Writer mid fin copied rv Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Q (conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero))))) A V Commit Words)
as(Ifin & W).

exact(conj(caller_table_links_frame fin t Exit (proj1 W))(admission_journal_frame fin t tx log Exit (proj2 W))).
Qed.
End Qz34fc.

Module Qz34fd.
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
Import Qz8c Qz184 Qz158 Qz680 Qze1 Qz67 Qz55 Qz4f5 Qz82 Qz3 Qz67e Qzd4.
Import Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qz890 Qz173 Qz1c6 Qz3b8.
Import Qz677 Qz378 Qz4a Qz51.
Import Qz1533.
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Import Qz4a.
Import Qz153e Qz5ad Qz189 Qz184 Qz67.
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.

Import Qz154a.
Import Qz1533 Qz1547 Qz1544 Qzdd2 Qz1545 Qz1535 Qzdca Qz55 Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz1534 Qz154b Qz154c Qz154d Qzdcd Qzad2 Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1676.
Theorem guarded_append_all_key_frames {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->
reached root start(guarded_storage_append deleting tail)s ->evaluate(guarded_storage_append deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s journal_key_length=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit /\heap_ptr_at z(heap_next hp bytes) /\(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)(heap_next hp bytes)outer) /\journal_older_frame s z hp log /\globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes)).
Proof.
intros M H Fit LogEnd J N Room T O Align At Run.
unfold guarded_storage_append in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell mid(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)Bound)as(Pos & End).
unfold gas_cell;apply W;left;rewrite frame_slot_offset by lia;lia. }
destruct(published_journal_payload_frame root start mid done_ deleting tail log n (panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z & fin & Next & Pub & Fz & Names & (Target & Copy & _ ) & Keep & Away).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold heap_ptr_at;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
split;[|split;[|exact(eq_trans Names G)]].
2:{ intros a Low Out;rewrite(Away a);[exact(W a(or_introl Low))|].
unfold journal_record_cells;destruct(journal_slot_range log n Room Bound);lia. }
intros outer Row Past i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key & K0 & Reg);exists key;split.
+ rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+ exact(journal_key_region_grow hp outer key(heap_next hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(newly_copied_journal_key s hp outer (heap_next hp bytes) Row Align).
+ unfold heap_next;apply aligned_align.
+ rewrite Id in T;rewrite <-(journal_lookup_key_width s hp outer bytes Row T Read);exact Span.
Qed.
Theorem jset_records_all_key_frames {F} root(start s t:state 64 F)hp log n tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
aligned 3 hp ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)top outer) /\journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top).
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(guarded_append_all_key_frames root start b last false publish_journal hp log n tab (Word x)(Word y)ret Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe & Older & Globals).
assert(Post:(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)(heap_next hp bytes)outer) /\journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes))).
{ split;[intros r Row Past;apply(Safe r (truncate_row_data s b hp r Mem Dom Byte Row));unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(reached_domain _ _ _ _ Next')(eq_sym(reached_domain _ _ _ _ At)))|split;[exact(eq_trans(Qzad2.reached_byte_order _ _ _ _ Next')(eq_sym(Qzad2.reached_byte_order _ _ _ _ At)))|rewrite Globals,G;reflexivity]]. }
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Post))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End Qz34fd.

Module Qz34fe.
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
Import Qz3 Qz318 Qz19cc Qzdcb Qze78 Qz81 Qz5 Qzae5.
Open Scope N_scope.

Local Definition publication (p:prog 64):=match p with
| Seq (Assign Global k _) (Seq (Call _ f _) _) =>
(bool_decide(k=strlit "journal_n") && bool_decide(f=strlit "htab_set"))%bool
| _=>false end.
Local Definition calls:=Eval vm_compute in fwd_iter 24(Qze78.callees(function_body guestFn_jset)).
Local Definition member f:=List.existsb(fun g=>bool_decide(f=g))calls.
Lemma publication_unique {F}(s u v:state 64 F):
code s=guest_table ->
reached(function_body guestFn_jset)s publish_journal u ->
reached(function_body guestFn_jset)s publish_journal v ->u=v.
Proof.
assert(Closed:List.forallb(excluded_entry publication member)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Path:checked_spine publication member(function_body guestFn_jset)=true)by(vm_compute;reflexivity).
intros C A B;exact(spine_site_unique publication member Closed _ s u v publish_journal Path C eq_refl A B).
Qed.
End Qz34fe.

Module Qz34ff.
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
Import Qz1c6 Qzd4 Qz3 Qz1 Qz1675 Qz4a Qzd52 Qz34fd Qzdcd Qz1554 Qz1ba Qzdd2 Qz184 Qz18 Qz81 Qz54 Qz3212 Qz34fe Qzdd3 Qz5 Qz890 Qz159 Qz8f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Theorem sender_jset_writer {F}(s t:state 64 F)hp tx log tab key val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
aligned 3 hp ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n hp ->leaf_table_slot s tx 16 tab ->owner_journal s tx log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_older_frame s en hp log /\ owner_journal en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Slot (Hist & num & Count & CapN & Targets) Run.
set(root:=function_body guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(jset_before_publication_frame root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(jset_records_all_key_frames root start s t hp log n tab ret M H Fit ltac:(lia) J Cap Count T Al0 At Run)
as(top & other & _ & Reach & _ & _ & _ & _ & _ & Ph & Retained & Older & _).
pose proof(publication_unique s z other (proj1 M) Site Reach)as <-.
unfold heap_ptr_at in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(jset_publishes_catalog root start s t hp log n tab ret
(fun tb _=>exists off,List.In off[16;48;64] /\leaf_table_slot s tx off tb)
M H Fit ltac:(lia) J Cap Count T (ex_intro _ 16(conj(or_introl eq_refl)Slot)) Targets At Run)
as(_ & zz & _ & Reach2 & _ & _ & _ & _ & _ & _ & NewTargets).
pose proof(publication_unique s z zz (proj1 M) Site Reach2)as <-.
pose proof Count as N.
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(owner_hist_at_entry s z en tx log hp next n Hist Count H Older D B
ltac:(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size) Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+ change(FLOOKUP(globals z |+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite frame_slot_offset by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb & ky & val0 & Cell & K0 & V0 & off & I & Dom & Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
* assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
* change(gas_cell z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell;rewrite Older;[exact Sl| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz34ff.
