From Candidate Require Import ProofBatch0098 ProofBatch0096 ProofBatch0099 ProofBatch0108 ProofBatch0110 ProofBatch0079 ProofBatch0089 ProofBatch0053 ProofBatch0006 ProofBatch0021 ProofBatch0000 ProofBatch0023 ProofBatch0036 ProofBatch0120 ProofBatch0063 ProofBatch0064 ProofBatch0066 ProofBatch0033 ProofBatch0013 ProofBatch0002 ProofBatch0007 ProofBatch0054 ProofBatch0001 ProofBatch0045 ProofBatch0039 ProofBatch0088 ProofBatch0012 ProofBatch0057 ProofBatch0003 ProofBatch0124 ProofBatch0125 ProofBatch0127 ProofBatch0122 ProofBatch0085 ProofBatch0062 ProofBatch0056 ProofBatch0011 ProofBatch0014 ProofBatch0044 ProofBatch0132 ProofBatch0046 ProofBatch0097 ProofBatch0084 ProofBatch0121 ProofBatch0074 ProofBatch0018 ProofBatch0034 ProofBatch0024 ProofBatch0129 ProofBatch0080 ProofBatch0130 ProofBatch0059 ProofBatch0094 ProofBatch0022 ProofBatch0067 ProofBatch0119 ProofBatch0069 ProofBatch0083 ProofBatch0102 ProofBatch0081 ProofBatch0061 ProofBatch0082 ProofBatch0035 ProofBatch0032 ProofBatch0076 ProofBatch0092 ProofBatch0095 ProofBatch0068 ProofBatch0077 ProofBatch0113 ProofBatch0131 ProofBatch0123 ProofBatch0103 ProofBatch0128 ProofBatch0112 ProofBatch0020 ProofBatch0087 ProofBatch0025 ProofBatch0091 ProofBatch0090 ProofBatch0118 ProofBatch0126 ProofBatch0114 ProofBatch0038 ProofBatch0104 ProofBatch0075 ProofBatch0078 ProofBatch0026 ProofBatch0051 ProofBatch0115 ProofBatch0116 ProofBatch0052 ProofBatch0117 ProofBatch0058 ProofBatch0037 ProofBatch0060 ProofBatch0004 ProofBatch0043 ProofBatch0049 ProofBatch0041 ProofBatch0040 ProofBatch0029 ProofBatch0010 ProofBatch0048 ProofBatch0047 ProofBatch0005 ProofBatch0055 ProofBatch0073 ProofBatch0028 ProofBatch0050 ProofBatch0072 ProofBatch0065 ProofBatch0009 ProofBatch0042 ProofBatch0019 ProofBatch0070 ProofBatch0071 ProofBatch0101 ProofBatch0111 ProofBatch0105.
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
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz3500.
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
Import Qz239f Qz22b1 Qz2404 Qz241d Qz28f0 Qz2425 Qz241f Qz2437 Qz29c0 Qz23e2 Qz242d Qz1a59 Qz1f42 Qzd59 Qzd62 Qzdb Qz2b9 Qz3 Qz2f5 Qz4ac Qz1 Qz2ef3 Qz1247 Qz12c7 Qz13ae Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qzd8a Qz22 Qzd57 Qz2f0 Qz17 Qz946 Qz2ff Qz60f Qz1ec9 Qz19d Qzf5b Qz7e Qz12f9 Qz50 Qz3093 Qz315f Qz30ac Qz3140 Qz3201 Qz3202 Qz3203 Qz3204 Qz2f87 Qz3115 Qz313b Qz3154 Qz1a3 Qz5 Qz1d6a Qz1181 Qz1d Qzef0 Qz162 Qz1c8 Qz889 Qz5f.
Import Qz34fb Qz34fa Qz34ff Qzf0b Qz3091 Qz67b Qz9ec Qz29a7.
Import Qz4b.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_frame_start)entry ->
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
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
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

Import Qz1f28 Qz1f27 Qz2fd5.
Lemma history_creation_sc (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log buf msg fence first r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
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
End Qz3500.

Module Qz3501.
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
Import Qz2f9 Qz232b Qz22b1 Qz2404 Qz242d Qz1a59 Qzd59 Qzd62 Qz3 Qz1 Qz1cad Qz2f73 Qz2ee9 Qz2f4e Qz1f27 Qz2f45 Qz17c2 Qz1bf Qze5 Qz248 Qzd57 Qz45b Qz1f2a Qz17 Qz946 Qz944 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz2f88 Qz3335 Qz1aa7 Qz30a3 Qz33be Qz2fdb Qz3140 Qz2fdc Qz1233 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec.
Open Scope N_scope.
Import Qzf0b Qz67b Qz33b6.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_nonce_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
cbn[Qz232b.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz242d.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz1a59.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
End Qz3501.

Module Qz3502.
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
Import Qz22b1 Qz21c6 Qz2c8 Qz1425 Qzd62 Qz1002 Qzd95 Qz17dc Qzdf2 Qzdf0 Qz3 Qz1 Qz1cad Qz2e57 Qz2f73 Qz1f27 Qz2eee Qz1569 Qz437 Qz17c2 Qz1bf Qze5 Qz248 Qz22 Qzd57 Qz45b Qz1c13 Qz45f Qz191 Qz17 Qz944 Qz2ff Qz60f Qz63b Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz30a5 Qz3501 Qz2fce Qz3140 Qz1233 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d Qz9ec Qz1c3a Qzdf1.
Open Scope N_scope.
Import Qzf0b Qz67b Qz33b6.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Lemma creation_child_watch watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
End Qz3502.

Module Qz3503.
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
Import Qz235d Qz22b1 Qz23f7 Qz29a7 Qz242d Qz2322 Qz25f2 Qz21c6 Qzd62 Qzdb Qz1 Qz1cad Qz2f40 Qz2f73 Qz2f3e Qz1cae Qz1b19 Qz17c2 Qz1bf Qz113c Qz22 Qz1c39 Qzd57 Qz45b Qz1bed Qz1ca6 Qz45f Qz1f28 Qz2ed3 Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qzef9 Qz7e Qz50 Qz51 Qz2fe1 Qz308f Qz3091 Qz2fcf Qz3500 Qz3502 Qz3087 Qz1b90 Qz1a3 Qzf0b Qz5 Qz67b Qz1d Qz9ec Qz2f3f Qz5f.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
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
assert(F:state_frame post=state_frame mid)by exact(Qz1cae.frame_set_var mid _ val _).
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
rewrite(Qz1c39.started_skip post w ret Hs Tail);reflexivity.
* discriminate E.
Qed.
End Qz3503.

Module Qz3504.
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
Import Qz242d Qzd62 Qzdb Qz3 Qz437 Qz1b19 Qz17c2 Qz436 Qz1bf Qz473 Qz113c Qz22 Qzd57 Qz45b Qz1c94 Qz400 Qz2ed3 Qz2edb Qz1f24 Qz17 Qz13a3 Qz1aa7 Qz2ff Qz60f Qzef9 Qz7e Qz50 Qz51 Qz2fd1 Qz2fcf Qz2fe0 Qz3503 Qz33b7 Qz34ef Qz1b90 Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz1d Qz9ec Qz2f3f Qz1175 Qz1173 Qz889 Qz5f.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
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
End Qz3504.

Module Qz3505.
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
Import Qz2081 Qz2252 Qz2094 Qz1f55 Qz3 Qz1d59 Qz437 Qz1bf Qz1c5 Qze5 Qz473 Qz22 Qz190c Qz17 Qz457 Qz10 Qz3414 Qz34fd Qz34f6 Qz3001 Qz3238 Qz3005 Qz1181 Qzc Qz2cd Qz5f.
Import Qzd6b Qz18a0 Qz20b8 Qz242d Qz2640 Qzd62 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1c6 Qz2e3 Qzd8a Qz113c Qz1ba9 Qzf Qz2a3 Qz13a3 Qz1c3f Qz2ea9 Qz60f Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3260 Qz2b72 Qz34ec Qz34ed Qz30fd Qz2e8f Qz30e8 Qz2e8e Qz2ecd Qz2ea6 Qz302c Qz30f2 Qz30ef Qz3031 Qz3033 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162 Qz2f1f Qz189c Qz4b.
Import Qz34fe Qz3504 Qz2f7b Qz2083 Qz2fd0 Qz2fcf Qz1a70 Qzdb Qz17c2 Qz2f3f Qzd91.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma history_creation_ready input ctxt s0 k (head a b:state 64 HostMemory.HostMemory) Live lower (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start (lower+1) ->saved_pair_words Qz1d.entry_call start (lower+1) ->
reached Qz1d.entry_call start driver head ->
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
unpaired_releases_from Qz1d.entry_call start (lower+1) ->saved_pair_words Qz1d.entry_call start (lower+1) ->
reached Qz1d.entry_call start driver head ->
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a (lower+1) M (Qz437.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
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
End Qz3505.

Module Qz3506.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd62 Qzdb Qz3 Qz1 Qz14f7 Qz436 Qze5 Qz1142 Qz2a3 Qz60f Qz4ae Qz7e Qz9ff Qz32a3 Qz32da Qz1a3 Qz5 Qz1d Qz2cd Qz2d4 Qz9ec Qz121b Qz468.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem history_prepared_credit input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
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
assert(Un:unpaired_releases_from Qz1d.entry_call start (lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:saved_pair_words Qz1d.entry_call start (lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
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
End Qz3506.

Module Qz3507.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz2aaf Qz2097 Qz1f57 Qz29d Qz3 Qz14f7 Qz13d3 Qz436 Qzd8a Qz22 Qz31c Qz2f0 Qzed1 Qz191 Qz17 Qz263d Qz2a3 Qz2c4 Qz2ff Qz60f Qz121f Qzd8e Qz19d Qz7e Qz9ff Qz32a3 Qz3506 Qz1e18 Qz322 Qz463 Qz1a3 Qz5 Qz1d Qz9ec Qz1221.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_system_meter input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell launch launched child head tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out(function_body guestFn_process_unchecked_system_transaction)sys ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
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
End Qz3507.

Module Qz3508.
Import Qz325f.
Import Qz30fd Qz325a Qz2b72 Qz3260 Qz30ef Qz3263.
Import BBCopy Qz31c.
Import Qz1a3 Qz50 Qz2f8b.
Import Qz3274.
Import Qz3273.
Import Qz326a.
Import Qz3277.
Import Qz2640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz1f46 Qz2094 Qz2095 Qz1f55 Qzd62 Qzf0a Qz454 Qz455 Qz1 Qz18f8 Qz44c Qz436 Qz1bf Qz1c5 Qz1c6 Qzd8a Qz190c Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz1911 Qz1fed Qz1ecd Qz1b2a Qz7e Qz51 Qz3041 Qz30e6 Qz30e4 Qz3024 Qz2e8f Qz30e0 Qz30e8 Qz2e8e Qz2e97 Qz3021 Qz30c3 Qz316a Qz3170 Qz316f Qz3031 Qz3033 Qz2d9a Qz18a4 Qz1e18 Qz463 Qzf0b Qz5 Qzd2f Qz1d Qz2cd Qz9ec Qz189c.
Import Qz3218 Qz3001 Qz31ef.
Import Qz206f Qz3237.
Import Qz3238 Qz30f2 Qz30e7.
Import Qz3278 Qz325e Qz3275 Qz4b Qz22 Qz209c Qz2097 Qz20fe Qzf43 Qz2ff.
Import Qz3 Qzd6c Qz32e7 Qz32e8 Qz32e9 Qz32eb Qz32ec Qz32ee Qz32f3 Qz3310 Qzd57.
Import Qz3311 Qz3312 Qz13c1.
Import Qz2e8d.
Import Qz3313.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached Qz1d.entry_call start driver s ->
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
assert(Uc:unpaired_releases_from Qz1d.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words Qz1d.entry_call start cut)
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
assert(Uc1:unpaired_releases_from Qz1d.entry_call start (cut+1))
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:saved_pair_words Qz1d.entry_call start (cut+1))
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
End Qz3508.

Module Qz3509.
Import Qz348a.
Import Qz3263.
Import Qz348e.
Import Qz348f Qz3257.
Import Qz30e0 Qz2e8d.
Import Qz3274.
Import Qz3273 Qz9ff.
Import Qz326a.
Import Qz3277.
Import Qzefa.
Import Qz3490.
Import Qz2b73 Qz3279.
Import Qz1175.
Import Qz3492 Qz3498 Qz21b1 Qz1444 Qz34cd.
Import Qz327d.
Import Qz34dd.
Import Qz34dc Qz34db Qz34ce Qz34cf.
Import Qz314f.
Import Qz2b93.
Import Qz30f3 Qz32a5.
Import Qz34e0 Qz3237.
Import Qz34df.
Import Qz34da.
Import Qz34d9 Qz40a.
Import Qz34d7.
Import Qz34d6.
Import Qz34d5.
Import Qz34d3 Qz34d4.
Import Qz34d2.
Import Qz3142 Qz34e1 Qz194f.
Import Qz32ac.
Import Qz32a9 Qz2b95.
Import Qz32ad.
Import Qz32b0.
Import Qz34e2 Qz13e5.
Import Qz2b97.
Import Qz2b8a.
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
Import Qzd6b Qz1a59 Qz1f57 Qz29d Qzd62 Qzf0a Qz3 Qz1 Qz18f8 Qz14f7 Qz13d3 Qz436 Qz1c6 Qzd8a Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz1911 Qzd8e Qz7e Qz2e71 Qz32a3 Qz3486 Qz32e2 Qz32e7 Qz2e8f Qz2e8e Qz3021 Qz3238 Qz3031 Qz3033 Qz2d9a Qz18a4 Qz1e18 Qz322 Qz4b9 Qz463 Qzf0b Qz5 Qzd2f Qz1d Qz2cd Qz9ec Qz5f5 Qz189c.
Import Qz26f0 Qz30d3 Qz3487 Qz30e3 Qz30e4 Qzd68 Qz1830.
Import Qz3024 Qzd6c.
Import Qz30ef.
Import Qz3453 Qz1c5.
Import Qz34e5 Qz3261 Qz2b72 Qz4b.
Import Qz3418 Qz3415 Qz3416 Qz3417.
Import Qz14e7 Qz9fd Qz30fd Qz30fc Qz19a2 Qz67e.
Import Qz341a Qz34e6.
Import Qz3260.
Import Qz32a6.
Import Qz3241.
Import Qz2e8a.
Import Qz34eb Qz3257 Qz30f2.
Import Qz3454 Qz3256 Qz67b Qz34d.
Import Qz3456.
Import Qz34ee Qz34ed.
Import Qz34f6.
Import Qz34fe.
Import Qz3505.
Import Qz2b96 Qz32bb Qz3263 Qz325a.
Import Qz32e6 Qzc31 Qz162.
Import Qz32a8.
Import Qz2ba8 Qz2ba7 Qz32ba Qz2b73 Qz32dc.
Import Qz3310 Qz32e8 Qz30e8 Qz3278 Qz3313 Qz3507.
Import Qz3314.
Import Qz32a4 Qz1cba.
Import Qz2ff Qz1a3.
Import Qz22 Qz31c.
Import Qz3275 Qz3276 Qz3083 Qz437 Qz13c1 Qz113c Qz50 Qz1c41 Qz2ea6 Qz2ea4 Qz3081 Qzf43 Qz3049 Qz2fff.
Import Qz2640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz1f46 Qz2094 Qz2095 Qzd62 Qzf0a Qz454 Qz1 Qz18f8 Qz44c Qz436 Qz1bf Qz1c5 Qz1c6 Qzd8a Qz190c Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz1911 Qz1fed Qz1ecd Qz1b2a Qz51 Qz3041 Qz30e6 Qz3024 Qz30e8 Qz2e97 Qz30c3 Qz316a Qz3170 Qz3031 Qz3033 Qz2d9a Qz18a4 Qz463 Qzf0b Qz5 Qzd2f Qz1d Qz9ec Qz189c.
Import Qz3218 Qz3001 Qz31ef.
Import Qz3237.
Import Qz30e7.
Import Qz3277 Qz206f Qz3049 Qz3081 Qz1c41 Qz2ea3 Qz3040 Qz1ace Qz3083 Qz2ea8 Qz2e8e Qz2c1 Qz2ce Qz1f55 Qz1b0a Qz10 Qz2ea6 Qz1b08 Qz13a3 Qz2cd Qz1be7 Qzc Qz250 Qz1e18.
Import Qz30f2 Qz316e Qz316f Qz30ee Qz1b90 Qz2049 Qzf47 Qz7e Qzf3a.
Import Qz3238 Qz3486 Qz2e8f Qz30e4 Qz30e1 Qz3453 Qz3487 Qz30e0 Qz30d3 Qz1830 Qz3021 Qz2e8a Qzd68 Qz455 Qz34d Qz323e Qz2e3.
Import Qz325f.
Import Qz30fd Qz325a Qz2b72 Qz3260 Qz30ef Qz3263.
Import BBCopy Qz31c.
Import Qz1a3 Qz50 Qz2f8b.
Import Qz3273.
Import Qz3278 Qz325e Qz3275 Qz4b Qz22 Qz209c Qz2097 Qz20fe Qzf43 Qz2ff.
Import Qz3 Qzd6c Qz32e7 Qz32e8 Qz32e9 Qz32eb Qz32ec Qz32ee Qz32f3 Qz3310 Qzd57.
Import Qz3311 Qz3312 Qz13c1.
Import Qz2e8d.
Import Qz3313 Qz3508.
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
unpaired_releases_from Qz1d.entry_call start high ->saved_pair_words Qz1d.entry_call start high ->
payment_seeds start high ->code start=guest_table ->reached Qz1d.entry_call start driver head ->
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
high<clock b ->payment_origin Live head a high ->Live a ->forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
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
assert(HeapWords:forall en,reached driver head Qz34d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_heap input ctxt s0 k high Qz34d.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qz34d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
history_setter_cells).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_high input ctxt s0 k high Qz34d.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qz34d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:under_output start Qz34d.finish_body en).
{ destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
exact(proj2(payment_code_publications input ctxt s0 k high Qz34d.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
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
assert(Uc:unpaired_releases_from Qz1d.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words Qz1d.entry_call start cut)
by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(raised_transaction_cut _ _ _ Uc Pc)as(Uplus & Pplus).
assert(Sc:payment_seeds start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qz34d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qz34d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
history_setter_cells).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qz34d.finish_body en ->creation_journal_names en log ->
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
assert(CodeWords:forall en,reached driver head Qz34d.finish_body en ->creation_journal_names en log ->
forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->contained_word b len p ->
history_code_accounts Qz34d.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qz34d.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
b len p (Incl b len Pick) Cell0 L).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M (Qz437.declaration_base _ _ _ D) Site ltac:(lia) ltac:(lia) ltac:(lia) Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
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
End Qz3509.

Module Qz350a.
Import Qz30e3 Qz30fd Qz3260 Qz3263 Qz30ef.
Import Qz33ab.
Import Qzd68 Qzd6b.
Import Qz33ac Qz3313 Qz2f8b.
Import Qz3274.
Import Qz3273.
Import Qz326a.
Import Qz3277.
Import Qz2640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz1f46 Qz2094 Qz2095 Qz1f55 Qzd62 Qzf0a Qz454 Qz455 Qz1 Qz18f8 Qz44c Qz436 Qz1bf Qz1c5 Qz1c6 Qzd8a Qz190c Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz1911 Qz1fed Qz1ecd Qz1b2a Qz7e Qz51 Qz3041 Qz30e6 Qz30e4 Qz3024 Qz2e8f Qz30e0 Qz30e8 Qz2e8e Qz2e97 Qz3021 Qz30c3 Qz316a Qz3170 Qz316f Qz3031 Qz3033 Qz2d9a Qz18a4 Qz1e18 Qz463 Qzf0b Qz5 Qzd2f Qz1d Qz2cd Qz9ec Qz189c.
Import Qz3218 Qz3001 Qz31ef.
Import Qz206f Qz3237.
Import Qz3238 Qz30f2 Qz30e7.
Import Qz3278 Qz325e Qz3275 Qz4b Qz22 Qz209c Qz2097 Qz20fe Qzf43 Qz2ff.
Import Qz3 Qzd6c Qz32e7 Qz32e8 Qz32e9 Qz32eb Qz32ec Qz32ee Qz32f3 Qz3310 Qzd57.
Import Qz3311 Qz3312 Qz13c1.
Import Qz2e8d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3484 Qz3427 Qz3388 Qz3313.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3488 Qz3509 Qz3485 Qz3424 Qz3420 Qz3421 Qz30d3 Qz1830.
Section Head.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links x) /\driver_stack_placed x.

Theorem ordinary_live_entry input ctxt s0 k (head:state 64 HostMemory.HostMemory) high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start high ->saved_pair_words Qz1d.entry_call start high ->
payment_seeds start high ->code start=guest_table ->reached Qz1d.entry_call start driver head ->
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
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->high<clock x ->
forall Inv,ordinary_storage_entry start head x bs pl rows n bo arr tx log buf dir msg fence first owns Inv.
Proof.
intros D start U P Seeds Cstart At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes last Prefix On Tick Inv.
assert(Uy:unpaired_releases_from Qz1d.entry_call start(high))
by(intros p0 s1 f args b ls sh A B C E T G;exact(U p0 s1 f args b ls sh A B C E ltac:(lia)G)).
assert(Py:saved_pair_words Qz1d.entry_call start(high))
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
assert(Keep:forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->high+1<=clock x ->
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
End Qz350a.

Module Qz350b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz2082 Qz2083 BBCopy Qz242d Qz1f55 Qz1ca3 Qzf0a Qz3 Qz13ce Qz1bf Qz250 Qz1c5 Qz1c6 Qze5 Qz1c2 Qz7f Qz248 Qz473 Qz113c Qz22 Qz31c Qz1207 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz457 Qz2ff Qz2f32 Qz2ff2 Qz2ea9 Qz60f Qz10 Qz7e Qzf17 Qz50 Qz1a3 Qzd6c Qz5 Qz3005 Qz1fce Qz1d Qzc Qz2f94 Qz2f95 Qz2f1f Qz2f3d Qz1175 Qz1173 Qz889 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Import ListNotations.

Definition selected_sender_rows(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz350b.

Module Qz350c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1f46 Qz1fec Qz2e13 Qz2c7d Qz60f Qz1fed Qz1ecd Qz1b2a Qz1a3 Qz5 Qz2ce7 Qz2c73 Qz350b Qz3005 Qz1d Qz2f95 Qz2dde.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst guest_table evaluate.
End Qz350c.

Module Qz350d.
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
Import Qzce4 Qz2d6c Qzcdb Qzfd7 Qz1c7 Qzdb Qz3 Qz2f5 Qz1 Qz516 Qzce6 Qz437 Qz10df Qz22 Qz31c Qzce5 Qz19ab Qz183d Qz17 Qz2ff Qz60f Qz7e Qz50 Qz10dc Qz1a3 Qz5 Qz1d Qz2dd9 Qz1a2 Qz112e Qz4b.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Definition output_slot_history {F}(start:state 64 F) lower bo off i:=
previous_slot_writes start lower bo off i /\
forall b z h t,reached Qz1d.entry_call start first_system_site b ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
evaluate(beacon_call,b)=(None,z) ->reached first_system_site b history_call_site h ->
state_frame h=state_frame z ->clock h<=clock z ->evaluate(history_call,h)=(None,t) ->
lower<=clock t ->gas_cell t bo off=gas_cell b bo off.
End Qz350d.

Module Qz350e.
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
Import Qz3027.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qz2fa9 Qz113c Qz2f7d Qz2e3 Qz13a3 Qz1f25 Qz437 Qz200f.
Import Qz2f8b Qz1ace Qz2082 Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz81 Qz2e6d Qzd8a Qz31c Qz13c1 Qz2ce8 Qz2c7d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa5 Qz2fa6 Qz2fa8 Qz2dde Qz2f1d Qz2f3d Qz2084.
Import Qz2faa Qz2fab Qz2f24 Qz2f94.
End Qz350e.

Module Qz350f.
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
Import Qz3027.
Import Qz2fb8 Qz350e.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qz2fa9 Qz113c Qz2f7d Qz2e3 Qz13a3 Qz1f25 Qz437 Qz200f.
Import Qz2f8b Qz1ace Qz2082 Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz81 Qz2e6d Qzd8a Qz31c Qz13c1 Qz2ce8 Qz2c7d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa5 Qz2fa6 Qz2fa8 Qz2dde Qz2f1d Qz2f3d Qz2084.
Import Qz2faa Qz2fab Qz2f24 Qz2f94.
End Qz350f.

Module Qz3510.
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
Import Qz3027.
Import Qz2fb8 Qz350e.
Import Qz3005 Qz350f.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qz2fa9 Qz113c Qz2f7d Qz2e3 Qz13a3 Qz1f25 Qz437 Qz200f.
Import Qz2f8b Qz1ace Qz2082 Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz81 Qz2e6d Qzd8a Qz31c Qz13c1 Qz2ce8 Qz2c7d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa5 Qz2fa6 Qz2fa8 Qz2dde Qz2f1d Qz2f3d Qz2084.
Import Qz2faa Qz2fab Qz2f24 Qz2f94.
End Qz3510.

Module Qz3511.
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
Import Qz3027.
Import Qz2fb8 Qz350e.
Import Qz3005 Qz350f.
Import Qz2f7b Qz2fd0 Qz3510.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qz2fa9 Qz113c Qz2f7d Qz2e3 Qz13a3 Qz1f25 Qz437 Qz200f.
Import Qz2f8b Qz1ace Qz2082 Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz81 Qz2e6d Qzd8a Qz31c Qz13c1 Qz2ce8 Qz2c7d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa5 Qz2fa6 Qz2fa8 Qz2dde Qz2f1d Qz2f3d Qz2084.
Import Qz2faa Qz2fab Qz2f24 Qz2f94.
End Qz3511.

Module Qz3512.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3025 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3511 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3512.

Module Qz3513.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3512 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3513.

Module Qz3514.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3513 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3514.

Module Qz3515.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3514 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3515.

Module Qz3516.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3515 Qz2de2 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3516.

Module Qz3517.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3516 Qz2de3 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3517.

Module Qz3518.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3517 Qz2de8 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3518.

Module Qz3519.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3518 Qz2de9 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3519.

Module Qz351a.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3519 Qz2dee Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz351a.

Module Qz351b.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz351a Qz2df0 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz351b.

Module Qz351c.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz351b Qz2e09 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz351c.

Module Qz351d.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz351c Qz2e0c Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz351d.

Module Qz351e.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz351d Qz2e0d Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz351e.

Module Qz351f.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz351e Qz2e0e Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz351f.

Module Qz3520.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz351f Qz2e0f Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3520.

Module Qz3521.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3520 Qz2e11 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3521.

Module Qz3522.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3521 Qz2e12 Qz2ddf Qz2e11 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3522.

Module Qz3523.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3522 Qz2e13 Qz2e12 Qz2ddf Qz2e11 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz3523.

Module Qz3524.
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
Import Qz327e Qz2dd1 Qzd62 Qz17dc Qzb38 Qz437 Qz751 Qz1853 Qz2d09 Qzdf8 Qz22 Qz31c Qz191 Qz17 Qz1879 Qz2d0a Qz1875 Qz2ff Qz60f Qz1565 Qz996 Qz7e Qz1a3 Qz5 Qz1d Qz1820 Qz634 Qz162 Qz1a2 Qz1c8 Qz1012 Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Example admission_sender_local:spine_slot environment_mark(strlit "sender")admission_binding=true.
Proof. vm_compute;reflexivity. Qed.

(* ordinary_fresh_invariant without the current transaction's return. *)

Theorem admission_price_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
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
End Qz3524.

Module Qz3525.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3523 Qz2e13 Qz2e12 Qz2ddf Qz2e11 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz2dd1 Qz3524 Qz17dc Qz1a2 Qz189c Qz1158 Qz751 Qz191 Qz1565.
Definition admission_price_step (start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs /\(forall p,caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation env admission_binding p ->lower<=clock p ->
caller_table_links p ->caller_table_links env).

Lemma admission_from_price input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_price_step start lower ->admission_index_step start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link & Pass).
split;[exact Link|intro Fresh].
destruct(admission_price_links input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells D U P Path Fresh)
as(p & Head & Tail & Time & Live).
exact(Pass p Head Tail Time Live).
Qed.
End Qz3525.

Module Qz3526.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qze6f.
Import Qze70.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.

Import Qzd6a Qzd64 Qzd63 Qz1444 Qz1175 Qz1173 Qz189b Qz436 Qz1158 Qz14f7.

Import Qz189c Qz1823 Qz1822.
Import Qzdf9 Qz9ec.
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
End Qz3526.

Module Qz3527.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Import Qz17fc Qzdf9 Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qza4 Qzae6 Qz1562.
Import panLang.
Import Qz3 Qz993 Qz994 Qz66d.
Local Abbreviation body:=(function_body guestFn_get_code).


Import Qz1871 Qz3057 Qz18a0 Qz3526 Qz189f Qz189c.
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
Import Qz1819 Qz1870 Qz147d Qz29d Qz99a Qzced.
Theorem admission_get_code_links input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body s ->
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
End Qz3527.

Module Qz3528.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1887 Qz16a0 Qz17f5 Qzca8 Qz99b Qz1569 Qz46b Qzcef Qz99a Qz147d Qz2f5 Qz29d Qz1306 Qzd56.
Local Abbreviation body:=(blob_price_body).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example keep_names:writer_keys_ok price_member names body=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz3055 Qz189c.
Theorem admission_blob_links input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body s ->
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
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzcef.block_pointer_after_init) _ _ _ _ Cs
(proj2 Qzcef.block_pointer_after_init)Full))in Bs.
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
End Qz3528.

Module Qz3529.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1882 Qz1881 Qz1880 Qz2d0b Qz156a Qzdf9 Qz147d Qzced.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control fee_primitive allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz3527 Qz3528 Qz3057 Qz18a0 Qz189c.
Theorem linked_admission_suffix input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out checked_account_tail s ->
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
End Qz3529.

Module Qz352a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Qz188a Qz2cf2 Qz2cf7 Qz2cf9 Qz1873 Qz220b.
Import Qz2cf5 Qz2cfa Qz2cfc Qz1830 Qzd2f.
Import Qz2d0c Qz2d0f Qz1880 Qz187d.

Import Qz3057 Qz3529 Qz18a0 Qz189c.
Theorem price_binding_links input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding p ->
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
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Qz188a.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qz188a.check_sender_argument p vs check ls rt C Args Look)).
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
End Qz352a.

Module Qz352b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qz187d Qz2d10 Qz2d11 Qz1880.
Import Qz2d1b Qz1883 Qz2cf2.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz14f7 Qz1564 Qz154e Qz996 Qzd6a Qzd62 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz9ff Qz60 Qz162 Qz2a0.
Import Qz1565.
Import Qz2d00 Qz173f.
Import Qz2d0a Qz2d09.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Import Qz2dd1 Qz352a Qz189c.
Theorem admission_after_price input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0116.Qz2ce9.admission_after_output as(Closed & Allowed & Bad).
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
End Qz352b.

Module Qz352c.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3525 Qz2e13 Qz2e12 Qz2ddf Qz2e11 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz2dd1 Qz3524 Qz17dc Qz1a2 Qz189c Qz1158 Qz751 Qz191 Qz1565.

Import Qz7e Qz352b.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_after_check start lower ->admission_price_step start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link & Pass).
split;[exact Link|intros p Head Tail Time Live].
destruct(admission_after_price input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)
as(bound & Edge & Post & Links).
exact(Pass p Head Tail Time bound Edge Post Links).
Qed.
End Qz352c.

Module Qz352d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a Qz146f.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz188d Qz188c Qz1873 Qz161.
Import Qz2cf3 Qz2cf5 Qz2cf6 Qz1830.
Import Qz2d0e Qz1881 Qz1880.

Import Qz3056 Qz3057 Qz18a0 Qz189c.
End Qz352d.

Module Qz352e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qz187d Qz2d10 Qz2d11 Qz1880.
Import Qz2d1b Qz1883 Qz2cf2.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz14f7 Qz1564 Qz154e Qz996 Qzd6a Qzd62 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz9ff Qz60 Qz162 Qz2a0.
Import Qz1565.
Import Qz2d00 Qz173f.
Import Qz2d0a Qz2d09.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Import Qz2dd1 Qz352a Qz189c.

Import Qz352d Qz10dd Qz5da.

Import Qz188a.
Lemma price_child_unique {F}(p x y:state 64 F):
code p=guest_table ->child_run admission_binding p after_check x ->
child_run admission_binding p after_check y ->x=y.
Proof.
intros M A B.
assert(No:forall ls rt,Qz7e.entry_call p(strlit "check_transaction")tx_args after_check ls rt ->False).
{ intros ls rt (vs & Args & Look & _).
pose proof(mapped_body p _ _ _ _ _ _ _ _ M ProofBatch0076.Qz188a.check_decl Look)as E.
vm_compute in E;discriminate E. }
unfold admission_binding in A,B.
inversion A;subst;[exfalso;eapply No;eassumption|].
inversion B;subst;[exfalso;eapply No;eassumption|].
match goal with E:Qz7e.entry_call ?st ?f ?args ?a ?ls ?rt,G:Qz7e.entry_call ?st ?f ?args ?b ?ms ?sh |- _=>
destruct(call_child_deterministic _ _ _ _ _ _ _ _ _ E G)as[? ?];subst end.
congruence.
Qed.
End Qz352e.

Module Qz352f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a Qz146f.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz188d Qz188c Qz1873 Qz161.
Import Qz2cf3 Qz2cf5 Qz2cf6 Qz1830.
Import Qz2d0e Qz1881 Qz1880.

Import Qz3056 Qz3057 Qz18a0 Qz189c.
Theorem second_account_linked_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out after_check p ->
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
destruct ProofBatch0076.Qz188d.shape_checks as(First & Pure & Slots & Shape).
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
(Qzdf8.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(caller_table_links_data p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qzdf8.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Links)as Live.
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
End Qz352f.

Module Qz3530.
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
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a.
Import Qz109a Qzddd Qz21f7 Qz146f Qzde9.
Import Qz188c Qz2cea.
Import Qz2ceb Qz2cf0 Qz220b Qzd57 Qz147d Qz161.
Import Qz2cf1 Qz188d Qz1843 Qz10a4 Qz101c Qz93e Qz1873 Qz1888 Qz21f6.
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
Qz7e.entry_call caller(edit_name balance)args body ls rt ->
body=sender_edit_body balance /\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C -> S (vs & A & Look & Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold has_word in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as <-|discriminate A].
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as <-;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.


Import Qz3057 Qz18a0 Qz3528 Qz189c.
Local Abbreviation watch:=(caller_table_links (F:=HostMemory.HostMemory)).
Theorem admission_edit_links input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding price ->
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
End Qz3530.

Module Qz3531.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qz187d Qz2d10 Qz2d11 Qz1880.
Import Qz2d1b Qz1883 Qz2cf2.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz14f7 Qz1564 Qz154e Qz996 Qzd6a Qzd62 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz9ff Qz60 Qz162 Qz2a0.
Import Qz1565.
Import Qz2d00 Qz173f.
Import Qz2d0a Qz2d09.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Import Qz2dd1 Qz352a Qz189c.


Import Qz21f6 Qz9e3 Qz1873 Qz352e Qz352f Qz3530 Qz2cf1.
Definition sender_edits_linked (start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding price ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0116.Qz2ce9.admission_after_output as(Closed & Allowed & Bad).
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
End Qz3531.

Module Qz3532.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz352c Qz2e13 Qz2e12 Qz2ddf Qz2e11 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz2dd1 Qz3524 Qz17dc Qz1a2 Qz189c Qz1158 Qz751 Qz191 Qz1565.

Import Qz7e Qz352e Qz188d.

Import Qz3531.
Definition admission_block_index (start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs.
Definition admission_updates start lower:=admission_block_index start lower /\sender_edits_linked start lower.

Lemma admission_from_updates input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_updates start lower ->admission_after_check start lower.
Proof.
intros D start U P (Index & Edit) pre m env first bs pl rows n bo arr ws cells Path.
split;[exact(Index pre m env first bs pl rows n bo arr ws cells Path)|].
intros p Head Tail Time bound Edge Post Live.
exact(admission_to_environment_links input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p bound D U P Path Head Tail Edge Live Edit).
Qed.
End Qz3532.

Module Qz3533.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a.
Import Qz21f6 Qz109a Qzddd Qz21f7 Qz146f Qzde9.
Import Qz1873 Qz188c Qz2cea.

Import Qz3056 Qz18a0 Qz3055 Qz189c.
Theorem admission_mutation_links input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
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
assert(Be:be mid=be b)by(rewrite(Qzdf8.reached_byte_order _ _ _ _ At);symmetry;exact(Qzdf8.reached_byte_order _ _ _ _ Next)).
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
End Qz3533.

Module Qz3534.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qze6f.
Import Qze70.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.

Import Qzd6a Qzd64 Qzd63 Qz1444 Qz1175 Qz1173 Qz189b Qz436 Qz1158 Qz14f7.

Import Qz189c Qz1823 Qz1822.
Import Qzdf9 Qz9ec.
Import Qzd5c Qzd57.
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
End Qz3534.

Module Qz3535.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd62.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Import Qz14a5 Qz1444 Qz9fd Qzc2d Qzc30 Qz9f7 Qz13e7 Qz6af.
Import Qz154e Qz18a5 Qz151c Qz14f2 Qz14e9 Qz14f0 Qz14be Qz14d5 Qz151b Qz17.
Import Parameters.

Import Qz1736 Qz17fc.
Import Ast.
Import Qz2cec Qzddf Qz1562 Qz3 Qz154e Qz50 Qz5 Qz7e Qz19d Qz1 Qz9b7 Qz9ec Qz6b0 Qz2ff.

Import Qz3534 Qz189f Qz18a0 Qz189c.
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
End Qz3535.

Module Qz3536.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd62.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Import Qz14a5 Qz1444 Qz9fd Qzc2d Qzc30 Qz9f7 Qz13e7 Qz6af.
Import Qz154e Qz18a5 Qz151c Qz14f2 Qz14e9 Qz14f0 Qz14be Qz14d5 Qz151b Qz17.
Import Parameters.

Import Qz1736 Qz17fc.
Import Ast.
Import Qz2cec Qzddf Qz1562 Qz3 Qz154e Qz50 Qz5 Qz7e Qz1 Qz9b7 Qz9ec Qz6b0 Qz2ff.
Import Qz2ced Qz2cee Qzde3 Qz684 Qz2a0 Qz993 Qz889 Qz19d Qz8c.
Import extra.

Import Qz3535 Qz189c Qz18a0.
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
End Qz3536.

Module Qz3537.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd62.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Import Qz14a5 Qz1444 Qz9fd Qzc2d Qzc30 Qz9f7 Qz13e7 Qz6af.
Import Qz154e Qz18a5 Qz151c Qz14f2 Qz14e9 Qz14f0 Qz14be Qz14d5 Qz151b Qz17.
Import Parameters.

Import Qz1736 Qz17fc.
Import Ast.
Import Qz2cec Qzddf Qz1562 Qz3 Qz154e Qz50 Qz5 Qz7e Qz1 Qz9b7 Qz9ec Qz6b0 Qz2ff.
Import Qz2ced Qz2cee Qzde3 Qz684 Qz2a0 Qz993 Qz889 Qz19d Qz8c.
Import extra.
Import Qz2cef Qz186c Qz1fb9 Qzd70 Qz161 Qzde2 Qz51.
Import Qzddd Qzde4 Qz63 Qz2a0 Qz131 Qza12.

Import Qz3536 Qz3057 Qz18a0 Qz189c.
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
End Qz3537.

Module Qz3538.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a.
Import Qz21f6 Qz109a Qzddd Qz21f7 Qz146f Qzde9.
Import Qz1873 Qz188c Qz2cea.
Import Qz2ceb Qz2cf0 Qz220b Qzd57 Qz147d Qz161.

Import Qz3531 Qz3533 Qz3537 Qz18a0 Qz189c.
Theorem admission_sender_edits input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz3538.

Module Qz3539.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3532 Qz2e13 Qz2e12 Qz2ddf Qz2e11 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz2dd1 Qz3524 Qz17dc Qz1a2 Qz189c Qz1158 Qz751 Qz191 Qz1565.

Import Qz7e Qz352e Qz188d.

Import Qz3531.

Import Qz3538.
End Qz3539.

Module Qz353a.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3532 Qz2e13 Qz2e12 Qz2ddf Qz2e11 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz2dd1 Qz3524 Qz17dc Qz1a2 Qz189c Qz1158 Qz751 Qz191 Qz1565.

Import Qz7e Qz352e Qz188d.

Import Qz3531.

Import Qz3538.

Import Qz31c Qz3539 Qz173e Qz14f7.
End Qz353a.

Module Qz353b.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz3026 Qz81 Qz2e6d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz3532 Qz2e13 Qz2e12 Qz2ddf Qz2e11 Qz2ce7 Qz2c7d Qz1fec Qz1a3 Qz2eb1 Qz2dde Qz2f1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.


Import Qz2dd1 Qz3524 Qz17dc Qz1a2 Qz189c Qz1158 Qz751 Qz191 Qz1565.

Import Qz7e Qz352e Qz188d.

Import Qz3531.

Import Qz3538.

Import Qz31c Qz3539 Qz173e Qz14f7.
Import Qz353a.
End Qz353b.

Module Qz353c.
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
Import Qz2f8b Qz2f7b Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fec Qz1fc4 Qz1 Qz81 Qz14f7 Qzce6 Qz2eb1 Qz2e6d Qz436 Qzce5 Qz198e Qz2e13 Qz198c Qz2d5f Qz12dd Qz2ecf Qz869 Qz12f3 Qz19a3 Qz60f Qz7fa Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz10dc Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz3005 Qzd2f Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f8d Qz2f95 Qz2fa6 Qz353b Qz2ddd Qz2dde Qz2f1d Qz19a9 Qz1a2 Qz1830.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz353c.

Module Qz353d.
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
Import Qz1990 Qzcdb Qz1 Qz436 Qz93e Qz198d Qz198e Qz4be Qz4bf Qz17 Qz4da Qz1e2c Qz3a5 Qz19d Qz7e Qz2dac Qz19b Qz5 Qzd2f Qz100d Qzbe8 Qz1a2 Qz173e Qz112e Qz1830 Qz1fea.
Import Qz1d Qzdb.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition beacon_to_input_table:=spine_route transaction_pointer_mark beacon_call_site.
Local Example pointer_after_beacon:unique_route beacon_to_input_table transaction_pointer_mark beacon_call_site payload_pointer_decl /\
preserved_slot_route(strlit "pl")beacon_to_input_table beacon_call_site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem installed_payload_matches_beacon {F}(start b:state 64 F)pl table count payload:
mapped start ->reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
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
End Qz353d.

Module Qz353e.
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
Import Qzd6a Qz16a0 Qzdb Qz2f5 Qz1edc Qz172a Qz17f5 Qz46 Qzd57 Qzdd7 Qz260 Qz1887 Qz3295 Qz15f7 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qz189c.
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
End Qz353e.

Module Qz353f.
Import Qz46b Qz9e3 Qz3.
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
Import Qz3528 Qz3530 Qz18a0 Qz3057 Qz464 Qz109f Qz1843 Qz16a0 Qz29d Qz101c Qz17dc Qz154e Qzdb Qz1 Qz161 Qz437 Qz751 Qz436 Qz248 Qz22 Qzc9f Qz31c Qzd57 Qz12dd Qz191 Qz17 Qz1736 Qz1888 Qz186c Qz2cf1 Qz188d Qz1873 Qz1562 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz353e Qz3295 Qz10a4 Qz1a3 Qz5 Qz67b Qz21f6 Qz220b Qz100d Qz1d Qz9ec Qz1a2 Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Local Abbreviation edit_name:=Qz3530.edit_name.
Local Abbreviation allowed:=Qz3530.allowed.
Local Abbreviation edits_checked:=Qz3530.edits_checked.
Local Abbreviation edits_bound:=Qz3530.edits_bound.

Definition fee_links {F} tx log (s:state 64 F):=caller_table_links s /\owner_journal s tx log.

Theorem admission_edit_tracked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding price ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding price ->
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
End Qz353f.

Module Qz3540.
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
Import Qz2c8 Qz2f5 Qz2f4 Qz17f5 Qz1766 Qz248 Qzd57 Qz260 Qz1622 Qz4bf Qz942 Qz188d Qz1565 Qz996 Qz7e Qz3295 Qz1618 Qz5 Qz1612 Qz6b0 Qz162 Qzfe2 Qz889 Qzb19 Qz189c.
Open Scope N_scope.

Local Definition before_fees (p:prog 64):=match p with
| Seq Skip (Dec k _ _ _) => bool_decide(k=strlit "blob_gas_fee")
| _=>false end.
Local Definition pre_fees:=before_mark before_fees(transaction_after_fresh false).
Local Definition fee_calls:=Eval vm_compute in fwd_iter 28(Qz942.callees pre_fees).
Local Definition fee_member f:=List.existsb(fun g=>bool_decide(f=g))fee_calls.
Lemma fee_journal_check:
List.forallb(Qz2f5.entry_ok journal_key fee_member)(functions guestAst)=true /\
keeps_key journal_key fee_member pre_fees=true /\
List.forallb(excluded_entry before_fees outside_transaction_entry)(functions guestAst)=true /\
checked_spine before_fees outside_transaction_entry(transaction_after_fresh false)=true /\
before_fees second_account_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Theorem admission_zero_journal {F}(pre mid q:state 64 F):
code pre=guest_table ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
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
code pre=guest_table ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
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
End Qz3540.

Module Qz3541.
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
Import Qz352e Qz2dd1 Qz352f Qzfd7 Qz29d Qzd59 Qz17dc Qz154e Qz3 Qz2f5 Qz1 Qz437 Qz751 Qz436 Qz2d09 Qz46b Qz22 Qz31c Qz99a Qzd57 Qz99b Qz191 Qz17 Qz9e3 Qz1736 Qz2cff Qz2d0a Qz1870 Qz1819 Qz2ce9 Qz187d Qz1873 Qz147d Qz1562 Qz60f Qz2d10 Qz1565 Qz19d Qz996 Qz7e Qz353f Qz3540 Qz1a3 Qz5 Qz67b Qz21f6 Qz220b Qz1d Qz9ec Qz1a2 Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Definition sender_edits_journal (start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding price ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0116.Qz2ce9.admission_after_output as(Closed & Allowed & Bad).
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
End Qz3541.

Module Qz3542.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz66d Qz6b5 Qzd62 Qz154e Qzdb Qz3 Qz1 Qz172a Qz46 Qzd64 Qz1935 Qzd57 Qzdd7 Qz260 Qz189e Qz17 Qzc30 Qz1736 Qz26da Qzd63 ProtectedGlobal Qzefa Qz3295 Qzd6c Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz1934 Qz1444 Qz189c Qzd75.
Import Qze58 Qz9f7 Qz1617 Qz1618 Qze55.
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
End Qz3542.

Module Qz3543.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz993 Qz18a0 Qz9b7 Qz6b5 Qzd62 Qz154e Qzdb Qz3 Qz1 Qz994 Qzd64 Qz260 Qz1622 Qz183 Qz17 Qz1736 Qz1562 Qz1577 Qzd63 Qz7e Qz50 Qz353f Qz3295 Qz3542 Qz1618 Qz5 Qz67b Qz9fd Qz9ec Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz189c.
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
End Qz3543.

Module Qz3544.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz18a0 Qz3057 Qz3536 Qz2a0 Qz154e Qzdb Qz3 Qzddd Qz1 Qzd70 Qz161 Qzd57 Qz17 Qz1736 Qz186c Qz2cef Qz1562 Qz50 Qz51 Qz353f Qz353e Qz3295 Qz3543 Qza12 Qzde2 Qz9ec Qz6b0 Qzd66 Qz889 Qz1fb9 Qzde4 Qzde3 Qz131.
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
End Qz3544.

Module Qz3545.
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
Import Qzd6a Qzdb Qz1edc Qz172a Qz46 Qzd57 Qzdd7 Qz260 Qz3295 Qz15f7 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qz189c.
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
End Qz3545.

Module Qz3546.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1557 Qz3056 Qz18a0 Qz3055 Qz2f9 Qz29d Qzd62 Qz154e Qz3 Qzddd Qz1 Qz436 Qzdf8 Qz22 Qzd57 Qz17 Qz9e3 Qz1736 Qz188c Qz17fc Qz1873 Qz146f Qz1562 Qz2ff Qz60f Qz7e Qz21f7 Qz50 Qz353f Qz353e Qz3545 Qz3295 Qzc2c Qz1a3 Qz5 Qz21f6 Qz2cea Qz1d Qz9ec Qz162 Qz1a2 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Definition sender_lookup_journal (start:state 64 HostMemory.HostMemory) lower:=
forall s t bs pl rows n bo arr tx log buf cell directory floor (extra:word 64->N->Prop) nib addr rv,
reached Qz1d.entry_call start (function_body guestFn_get_account) s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owner_journal s tx log ->owner_journal t tx log.

Theorem admission_mutation_journal input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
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
assert(Be:be mid=be b)by(rewrite(Qzdf8.reached_byte_order _ _ _ _ At);symmetry;exact(Qzdf8.reached_byte_order _ _ _ _ Next)).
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
End Qz3546.

Module Qz3547.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz3055 Qz9b7 Qzd62 Qz154e Qz1543 Qz14e9 Qz1545 Qz3 Qz2f5 Qz1 Qz436 Qz22 Qzd57 Qz260 Qz17 Qz9e3 Qz1736 Qz17fc Qz1562 Qz2ff Qz60f Qz19d Qz7e Qz353f Qz3545 Qz3543 Qz1a3 Qz5 Qz1d Qz9ec Qz6b0 Qz162 Qze63 Qzd0d Qzd19 Qzaea.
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
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
2:{ assert(Check:List.forallb(Qz2f5.entry_ok journal_key ws_member)(functions guestAst)=true /\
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
reached Qz1d.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz3547.

Module Qz3548.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1557 Qz18a0 Qz2a0 Qz154e Qz3 Qz2f5 Qz1 Qz437 Qz22 Qz260 Qz17 Qz1736 Qz2ff Qz60 Qz19d Qz7e Qz50 Qz3545 Qz3546 Qz3543 Qz3547 Qzc2c Qza12 Qz5 Qzae9 Qz1d Qz1471.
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
assert(E:reached Qz1d.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
assert(Check:List.forallb(Qz2f5.entry_ok journal_key empty_account_family)(functions guestAst)=true /\
keeps_key journal_key empty_account_family empty_sender_call=true)by(vm_compute;split;reflexivity).
exact(admission_owner_older b mid bs pl rows n bo arr tx log _ hp top Group LbLinks ltac:(lia) EndJ
(run_keeps_key _ _ (proj1 Check)(empty_sender_call,b) (path_code _ _ (proj1 M) _ _ E) (proj2 Check) _ _ Call)
Hp Top (proj1 Span) Dom Byte (fun a _ H=>Keep a H) Jb).
Qed.
End Qz3548.

Module Qz3549.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qz437 Qz22 Qz31c Qz17 Qz147d Qz2ff Qz60f Qz3544 Qz3541 Qz3548 Qz3546 Qz3543 Qz1a3 Qz5 Qz220b Qz1d.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Theorem sender_edits_from_writes input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz3549.

Module Qz354a.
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
Import Qz7f Qz183 Qz161 Qz68b Qz19d Qz63 Qz51 Qz464 Qz123 Qz3 Qz689 Qzdb.
Import Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz3e Qz8c Qz9ff.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz9b4 Qz1a2 Qz2a0 Qz4be.
Import Qz682 Qz39b Qz46 Qz4d.
Import Qz1418.
Import Qz1 Qz159 Qzd57 Qzd83 Qzdd8 Qzdd7 Qzdd6 Qz191 Qz17 Qz7e Qz50 Qz5 Qz49 Qz162 Qz4b.
Import alignment.
Import Qz46.
Import Qz1617 Qz5c4 Qz186 Qz183 Qz63.
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.

Import Qz1618.
Import Qz1418 Qz162d Qz162a Qzdde Qz162b Qz15f1 Qzdd6 Qz51 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1419 Qz1630 Qz1631 Qz1632 Qzdd9 Qzb06 Qz1c8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz172c.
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
split;[exact(eq_trans(reached_domain _ _ _ _ Next')(eq_sym(reached_domain _ _ _ _ At)))|split;[exact(eq_trans(Qzb06.reached_byte_order _ _ _ _ Next')(eq_sym(Qzb06.reached_byte_order _ _ _ _ At)))|rewrite Globals,G;reflexivity]]. }
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Post))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End Qz354a.

Module Qz354b.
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
Import Qz3 Qz2f4 Qz17f5 Qzdd7 Qz942 Qz7e Qz5 Qzb19.
Open Scope N_scope.

Local Definition publication (p:prog 64):=match p with
| Seq (Assign Global k _) (Seq (Call _ f _) _) =>
(bool_decide(k=strlit "journal_n") && bool_decide(f=strlit "htab_set"))%bool
| _=>false end.
Local Definition calls:=Eval vm_compute in fwd_iter 24(Qz942.callees(function_body guestFn_jset)).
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
End Qz354b.

Module Qz354c.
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
Import Qz2a0 Qzdb Qz3 Qz1 Qz172b Qz46 Qzd57 Qz354a Qzdd9 Qz1637 Qz260 Qzdde Qz183 Qz17 Qz7e Qz50 Qz3295 Qz354b Qzddf Qz5 Qz9b4 Qz162 Qz8c Qz4b.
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
End Qz354c.

Module Qz354d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz3534 Qz18a0 Qzd62 Qz154e Qzdb Qz3 Qz1 Qz46 Qzd57 Qz183 Qz17 Qz1736 Qz2cec Qz1562 Qz2ff Qz353f Qz3295 Qz3544 Qz3542 Qz3543 Qz354c Qz9fd Qz9ec Qz6b0 Qz162 Qzd66 Qz889 Qz8c Qzde3.
Open Scope N_scope.
Import Parameters.

Import Ast.
Theorem sender_jset_history {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
leaf_table_slot s tx 16 tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->

fee_links tx log s ->owner_journal t tx log.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V (Fit & Cover) Run (Links & Old).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(sender_jset_writer s t hp tx log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V A ltac:(lia) TxFit Slot Old Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write & Je).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact(proj2 Slot)| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

apply(admission_journal_frame fin t tx log Frame).
refine(admission_set_history bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _
ltac:(intro E;discriminate E) Member Se (path_mapped _ _ _ _ M At) Te Ke Ve Fit Cover Body Je).
refine(journal_caller_links s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low ltac:(lia)
(ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span))))) Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
apply Write;lia.
Qed.
Import extra.
Theorem sender_write_history {F}:admission_write_history (F:=F).
Proof.
intros s t bs pl rows n bo arr tx log buf cell dir floor extra expr out key value
M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run (Links & Old).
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

apply(admission_journal_frame z (set_locals(locals s)z) tx log eq_refl).
exact(sender_jset_history en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap Slot eq_refl eq_refl eq_refl Q Body
(conj(caller_table_links_frame s en eq_refl Links)(admission_journal_frame s en tx log eq_refl Old))).
Qed.
End Qz354d.

Module Qz354e.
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
Import Qz2dd1 Qz751 Qz191 Qz60f Qz1565 Qz7e Qz353f Qz3541 Qz3549 Qz354d Qz5 Qz1d Qz1a2 Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Theorem environment_owner_history input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->

child_run admission_binding p after_check bound ->
caller_table_links bound ->

forall tx log,
FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->fee_links tx log e.
Proof.
intros D start U P Path Head Tail Edge Links.
exact(admission_to_environment_journal input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links (sender_edits_from_writes input ctxt s0 k lower D U P sender_write_history)).
Qed.
End Qz354e.

Module Qz354f.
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
Import Qz352e Qz2dd1 Qz352f Qzfd7 Qz29d Qzd59 Qz17dc Qz154e Qz3 Qz2f5 Qz1 Qz437 Qz751 Qz436 Qz2d09 Qz46b Qz22 Qz31c Qz99a Qzd57 Qz99b Qz191 Qz17 Qz9e3 Qz1736 Qz2cff Qz2d0a Qz1870 Qz1819 Qz2ce9 Qz187d Qz1873 Qz147d Qz1562 Qz60f Qz2d10 Qz1565 Qz19d Qz996 Qz7e Qz353f Qz3540 Qz1a3 Qz5 Qz67b Qz21f6 Qz220b Qz1d Qz9ec Qz1a2 Qz189c.
Import Qz3297.
Open Scope N_scope.
Definition indexed_admission (start site e:state 64 HostMemory.HostMemory) lower :=
admission_route start site e lower /\
exists pre mid first bs pl rows n bo arr ws cells,
admission_index_path start pre mid e first lower bs pl rows n bo arr ws cells.

Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Import Qz3295 Qz354e Qz3524 Qz352b Qz1158.
Theorem indexed_environment_owner input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->
forall tx log,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->owner_journal e tx log.
Proof.
intros D start U P Path Index tx log Ts J.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells M
(declaration_base _ _ _ D) U P Path Index)as Fresh.
destruct(admission_price_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path Fresh)
as(p & Head & Tail & Time & Live).
destruct(admission_after_price input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)
as(bound & Edge & Post & Links).
exact(proj2(environment_owner_history input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links tx log Ts J)).
Qed.
End Qz354f.

Module Qz3550.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz109f Qzc7e Qzd59 Qz3287 Qz437 Qz22 Qz39b Qzd57 Qz17 Qz10b9 Qz328f Qz2ff Qz60f Qz7e Qz21f9 Qz65a Qz1a3 Qz5 Qz100d Qz1d Qz162 Qz3289 Qz3285 Qz1a2 Qz4b.
Import Qz166f Qz1565 Qz99b Qz431 Qz5f2 Qz5da Qz634 Qz5f9 Qz10ab Qz10c0 Qz2f5 Qz2f4 Qz942 Qz19d Qz31f.
Open Scope N_scope.
Local Abbreviation fresh := Qz166f.fresh_tx_call.
Local Abbreviation rest := (transaction_after_fresh false).
Definition ordinary_ts_allow:=outside_names(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"verify_stateless_new_payload"]).

Definition fresh_children:=Eval vm_compute in call_closure 5000 [](Qz942.callees fresh).
Definition fresh_member f:=existsb(fun k=>bool_decide(k=f))fresh_children.
Example edit_room_checks:
forallb(Qz2f5.entry_ok(strlit "ts")ordinary_ts_allow)(functions guestAst)=true /\
keeps_key(strlit "ts")ordinary_ts_allow rest=true /\
output_tail_floor_check rest=true /\
forallb(excluded_entry receipt_writer_observer fresh_member)(functions guestAst)=true /\
excludes_site receipt_writer_observer fresh_member fresh=true /\
receipt_writer_observer tx_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
End Qz3550.

Module Qz3551.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qzd6b Qz109f Qz1738 Qzd62 Qz46b Qz39b Qz12dd Qz17 Qz946 Qz4b8 Qz4d1 Qz3a5 Qz2ff Qz19d Qz31f Qz7e Qz1822 Qz18be Qz19b Qz1a3 Qz5 Qz100d Qz1d Qzbe8 Qz1a2.
Open Scope N_scope.




Local Example wrapper_lookup:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst message_wrapper descriptor_tail.







Import Qz51 Qz18bb Qzf0b Qzd6c Qz1179.
Import Qzd59 Qz2f5 Qz99a.
Lemma journal_return {F}(s t:state 64 F) p r log:
code s=guest_table ->keeps_key(strlit "journal")after_init_name p=true ->
evaluate(p,s)=(r,t) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals t)(strlit "journal")=Some(ValWord log).
Proof.
intros C Check Run J.
rewrite(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) (p,s) C Check _ _ Run);exact J.
Qed.

Definition settlement_group {F}(s:state 64 F)bo:=
exists bs pl rows n arr tx log buf msg fence first,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.

Lemma settlement_group_same {F}(s t:state 64 F)bo:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
settlement_group s bo ->settlement_group t bo.
Proof.
intros G D E (bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & J & Tables).
exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first.
split;[rewrite (f_equal snd G : globals t=globals s);exact J|].
exact(runtime_message_tables_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ G D E Tables).
Qed.
End Qz3551.

Module Qz3552.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2f9 Qz464 Qz3 Qz1 Qz1c83 Qzc21 Qz46b Qz4d1 Qz63 Qz100e Qz31f Qz7e Qz51 Qz3551 Qz52 Qz19b Qz5 Qz100d Qz3284.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.
Definition ether_call(args:list(exp 64)):=panLang.Call(Some(None,None))(strlit "create_ether")args:prog 64.
Definition ether_mark:=Qz4d1.invokes_name(strlit "create_ether").
Definition is_credit (p:prog 64):=match p with
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "create_ether")
|_=>false end.


Import extra.
Lemma division_data {F}(s t:state 64 F)x ret:code s=guest_table ->has_word s(strlit "x")x ->
evaluate(function_body guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C X E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(udiv_nonzero_frame en z v x (n2w 5) C eq_refl eq_refl ltac:(discriminate) Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound small_division_tail eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail)as R end.
exact(eq_trans R D).
Qed.

Definition credit_reader f:=bool_decide(f=strlit "udiv_small5") || arithmetic_reader 5 f.


Fixpoint credit_path (p:prog 64):bool:=match p with
|Dec _ _ _ q=>credit_path q
|DecCall _ _ f _ q=>negb(bool_decide(f=strlit "create_ether")) && credit_reader f &&credit_path q
|Seq a (Seq b rest)=>is_credit a && is_credit b &&
match collect_sites ether_mark rest with nil=>true|_=>false end
|_=>false end.
End Qz3552.

Module Qz3553.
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
Import alignment.
Import Qz109b Qz2a0 Qzdb Qz3 Qzddd Qz109c Qz46 Qz17 Qz2ff Qz19d Qz7e Qz50 Qz51 Qz3551 Qzc2c Qz684 Qzdea Qz5 Qz162 Qzde9 Qz1a2 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Definition joint_credit {F} bo (word:word_lab 64)(s:state 64 F):=
settlement_group s bo /\gas_cell s bo 32=word.

Lemma joint_credit_frame {F} bo word (s t:state 64 F):
state_frame t=state_frame s ->joint_credit bo word s ->joint_credit bo word t.
Proof.
intros E (Group & Slot);split.
- exact(settlement_group_same s t bo (f_equal (@memory_globals F) E)
(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E) Group).
- unfold gas_cell in *;rewrite (f_equal (@memory 64 F) E : memory t=memory s);exact Slot.
Qed.

Lemma settlement_floor {F}(s:state 64 F)bo hp:
settlement_group s bo ->heap_ptr_at s hp ->w2n bo+72<=w2n hp.
Proof.
intros(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & _ &
h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) Hp.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
exact(proj2(proj2(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto)))).
Qed.






Import Qz1 Qz2f9.
End Qz3553.

Module Qz3554.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62 Qzdb Qz3 Qz1 Qz109c Qz46 Qzd57 Qzdd9 Qz17 Qz2ff Qz7e Qz3553 Qz3551 Qzddf Qz17a3 Qz16f0 Qzd6c Qz5 Qz162.
Import Qzd59 Qz2f5.
Import Qz19d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.







Section Journal.
Context {F:Type}(root:panLang.prog 64)(start:state 64 F)(bo:word 64)(saved:word_lab 64).
Local Abbreviation P:=(joint_credit bo saved).
Hypothesis Map:mapped start.






End Journal.
End Qz3554.

Module Qz3555.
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
Import alignment.
Import Qz1e66 Qz1502 Qzd59 Qz2f5 Qz437 Qz46b Qz22 Qz99b Qz17 Qz10b9 Qzfdd Qz60f Qz19d Qz7e Qz3554 Qz3553 Qz1a3 Qz5 Qz1d Qz3285 Qz1a2.
Import Qz9e5 Qz99a Qzced Qz17e Qzdfe Qz9ec Qz6b7 Qzd62 Qzd6c Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import SourceSemantics Parameters.
Definition credit_clear_journal {F}(s:state 64 F) bo:=
exists bs pl rows n arr tx log buf msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\ w2n log+journal_bytes<=w2n bo /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
storage_key_order bs tx /\FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) /\
w2n(block_key_address bs)+64<=w2n bo.

Theorem settlement_journal input ctxt s0 k en bo lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
forall p u word,reached tx_body en p u ->joint_credit bo word u ->
credit_clear_journal u bo.
Proof.
intros D start U P Root Time Bo p u word Visit (Group & Slot).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(observed_block_allocation _ _ start en lower ProofBatch0128.Qz3285.transaction_output_observer M B U P
Root Time)as(other & init & Name & Init & Ptr & To);rewrite Bo in Name;injection Name as <-.
destruct(journal_before_block_output start init bo M B Init Ptr)as(key & j & KeyLo & Below & Stable).
destruct(Stable _ _ (reached_trans _ _ _ _ _ _ To Visit))as(J & Capacity & _).
destruct Group as(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Journal & Tables).
pose proof Tables as(hp & old & fresh & warm & H & A & Cap & Pos & X & Y & Z & Top & Bs & Ts & _).
rewrite Journal in J;injection J as <-.
destruct output_workspace_checks as(_ & _ & _ & Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad Init)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub (reached_trans _ _ _ _ _ _ To Visit))as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D Reach Full Bs Ts Pos)as(otherlog & Lo & Hi & Entry).
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cs.
pose proof(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Cs
(proj1(proj1 journal_globals_fixed)) Full))as StableJ.
rewrite Journal,Entry in StableJ;injection StableJ as <-.
pose proof(block_key_above_record bs ltac:(lia))as StartKey.
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(base & BG & Sk).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & StableKey & Keeps & _).
exists base,pl,rows,n,arr,tx,log,buf,msg,fence,first.
refine(conj Tables(conj _(conj Hi(conj Below(conj Journal(conj Capacity(conj (conj StartKey _) (conj _ _))))))));try lia.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs StableKey Full));exact Sk.
Qed.
End Qz3555.

Module Qz3556.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd6b Qz464 Qzdb Qz3 Qz17a7 Qz17ad Qz1 Qz2f4 Qz17e Qz46 Qz17 Qz942 Qza4 Qz944 Qz2ff Qz945 Qz50 Qz51 Qz19d Qz31f Qzeaf Qz7e Qz461 Qzd6c Qz1172 Qz5 Qz67b Qz9fd Qz9ec Qz6b7 Qz6b0 Qz162 Qz1a2 Qz889 Qz4b.

Import Qz328e Qz328c Qz328d Qz2f5 Qzefd Qzdec Qz39b.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Example clear_record_checks:
forallb(entry_ok(strlit "ts")edit_child)(functions guestAst)=true /\
keeps_key(strlit "ts")edit_child clear_storage=true /\
forallb(entry_ok(strlit "sk_buf")edit_child)(functions guestAst)=true /\
keeps_key(strlit "sk_buf")edit_child clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.
End Qz3556.

Module Qz3557.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz17a7 Qz17ad Qz1 Qzd57 Qz17 Qz2ff Qz50 Qz7e Qzdeb Qzefd Qz17a3 Qzd6c Qzdec Qz1172 Qz67b Qz9fd Qz6b0 Qz162 Qz889.

Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem credit_mark_output {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low & Len & Top).
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run bo 72 a
Low ltac:(lia)ltac:(lia)((proj1(apart_as_segments _ _))Apart _ _ Own)
Cell).
Qed.

Theorem credit_delete_output {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=w2n bo ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Below Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low & Len & Top).
assert(Disjoint:apart_from(fun b len=>b=bo /\len=72)row).
{ intros b len b' len' [-> ->] Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(runtime_delete_writes inside last row next v Ready (proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(apart_cell row bo 72 a Disjoint Cell)).
unfold contained_word in Cell;apply Writes;[left;lia|lia].
Qed.
End Qz3557.

Module Qz3558.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz464 Qzdb Qz3 Qz2f5 Qz17a7 Qz1ead Qz3556 Qz2f4 Qz17e Qzd57 Qz17 Qzdfe Qz942 Qz944 Qz945 Qz1179 Qz19d Qz31f Qzeaf Qz7e Qz115a Qz50 Qz51 Qz3557 Qzd6c Qz5 Qz67b Qz9ec Qz1eb3 Qz6b7 Qz1175 Qz1a2 Qz1173 Qz889 Qz18f4.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Theorem credit_clear_output {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n(block_key_address bs)+64<=w2n bo ->w2n log+journal_bytes<=w2n bo ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
forall a,contained_word bo 72 a ->memory t a=memory en a.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 a Cell.
set(buf:=block_key_address bs)in *.
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run0)
as[Early|(caller & z0 & last & value & At & Seen0 & Entry & Eval & Exit)].
- exact(f_equal(fun d=>fst d a)Early).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_ & _ & ClosedSk & RootSk).
exact(eq_trans(proj2(reached_keeps_key _ _ ClosedSk _ _ _ _ (proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>memory z a=memory en a).
assert(Same:forall u v,memory_globals v=memory_globals u ->P u ->P v).
{ intros u v Data Old;unfold P in *;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed & Check).
assert(Prefix:P caller).
{ refine(reached_prefix_sound delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en storage_clear_delete_call caller (proj1 Map)(reached_root _ _)eq_refl At eq_refl).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good u v out
(path_code _ _ (proj1 Map) _ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(path_code _ _ (proj1 Map) _ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ Live).
exact(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(indexed_storage_clear_reached_call en u p (strlit "htab_set") args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(runtime_message_tables_same_data u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
unfold P;rewrite(credit_mark_output en z v bs pl rows n bo arr tx log builder msg fence first rv a Map Rz AtBody Run Cell);exact Live.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(storage_key_range z v buf rv Code (Key z AtBody)
ltac:(pose proof(w2n_lt bo);lia)Run)as(_ & Words).
unfold P;rewrite Words.
* exact Live.
* right;unfold contained_word in Cell;lia. }
destruct(indexed_storage_clear_reached_call en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links At
ltac:(split;reflexivity) eq_refl)as(Tables & _ & _ & _ & Whole & _).
assert(TablesZ:R z0)by exact(runtime_message_tables_same_data caller z0 bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry) Tables).
assert(Outer:gas_cell z0 tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z0)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z0 clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen0)as Binding.
assert(J:FLOOKUP(globals z0)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z0)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(credit_delete_output en z0 last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Below Seen0 Eval Cell).
change(memory(state_frame z0)a=memory en a);rewrite Entry;exact Prefix.
Qed.
End Qz3558.

Module Qz3559.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzdb Qz3 Qz1eb2 Qz1ea6 Qz1ea7 Qz1ead Qzd57 Qz17 Qzdfe Qz1179 Qz115a Qz50 Qz51 Qzd6c Qz5 Qz67b Qz9ec Qz1eb3 Qz6b7 Qz6b0 Qz1175 Qz1173 Qz889 Qz18f4.

Import Qz3555 Qz3551 Qz3558 Qz3553 Qz46 Qzd62 Qz2ff Qz1eb4 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).


Definition credit_clear_fields {F}(s:state 64 F):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec).

Theorem credit_clear {F}(s t:state 64 F)bo saved ret:
mapped s ->credit_clear_journal s bo ->credit_clear_fields s ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
joint_credit bo saved s ->joint_credit bo saved t.
Proof.
intros M (bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Tables & Before & After & Gap & J & Cap & Order & Key & Buffer)
Fields Run (Group & Slot).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Fields bs tx Bs Ts)as(Reads & Floor & Links).
pose proof(settlement_floor s bo hp Group Ptr)as Fit.
split.
- exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;split.
+ exact(journal_return s t clear_storage _ log (proj1 M) eq_refl Run J).
+ exact(proj1(returning_indexed_storage_clear s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Run)).
- unfold gas_cell;rewrite(credit_clear_output s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Buffer Gap Run);[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3559.

Module Qz355a.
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
Import alignment.
Import Qz109f Qzdb Qz3 Qz109c Qz17 Qz2ff Qz19d Qz31f Qz7e Qz3552 Qz3553 Qz3551 Qz684 Qz19b Qz5 Qz100d Qz1a2.
Import Qz3559.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Definition credit_live {F} bo (s:state 64 F):=settlement_group s bo /\credit_clear_fields s.
End Qz355a.

Module Qz355b.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qz2a0 Qzc7e Qzdb Qz10c6 Qz191 Qz17 Qz946 Qz3a5 Qz2ff Qz10f3 Qz7e Qz10e8 Qz3551 Qzc2c Qz19b Qz5 Qz1d Qzbe8 Qz3ad Qz1a2 Qzfe2 Qz10f0.
Open Scope N_scope.

Local Example receipt_invoke_path:
prefix_target process_message_binding [] descriptor_tail=Some invoke_message.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst message_wrapper descriptor_tail.
End Qz355b.

Module Qz355c.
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
Import option.
Import asm.
Import Qz2a0 Qzdb Qz2f5 Qz1 Qz2212 Qz1057 Qz46b Qz1048 Qz9e4 Qz21f3 Qz99a Qz1049 Qzd31 Qz99b Qz4be Qz754 Qz21ee Qz384 Qz100e Qz19d Qzd40 Qz7e Qz1a3 Qz5 Qz182a Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The beneficiary points into the input, before the state tables. The
   payload header object itself is built after those tables. *)
Theorem raw_beneficiary_below_block input ctxt s0 k before st raw q t bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start exec_call before ->
reached Qz1d.entry_call start header_address_site st ->has_word st(strlit "raw")raw ->
reached exec_call before q t ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
w2n(raw+n2w 32)%w+27<=w2n bs.
Proof.
intros D start At Rst Raw To Name.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0059.Qz1057.header_before_execute as(Unique & Closed & Good & Bad & Outside & Safe).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(p & h2 & Mark & To2 & Path).
pose proof(reached_selected header_bind_mark _ _ _ _ C To2 Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ To2)as Ch.
destruct location_keys_checked as(_ & _ & Names & _).
rewrite (proj2(reached_keeps_key _ _ Names _ _ _ _ Ch
(eq_refl:keeps_key(strlit "bs")after_init_name header_binding=true)
(reached_trans _ _ _ _ _ _ Path To)))in Name.
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C To2)as(u & Site & Route).
destruct(setup_transaction_spans_before_block input ctxt s0 k u D Site)as(si & pl & block & Si0 & O & P & B & Fl0 & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(header_binding_scan_data u h2 pl arr n (path_code _ _ C _ _ Site) P Arr Count ltac:(lia) Route)as(_ & Mem & G & _ & _ & Loc).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k u D Site)
as(i & payload & fin & b & _ & Si1 & Pl1 & _ & _ & Room & Gap & _ & _ & Bg & Limit).
unfold has_word in Si1,Pl1;rewrite Si0 in Si1;injection Si1 as <-;rewrite P in Pl1;injection Pl1 as <-.
rewrite G,Bg in Name;injection Name as <-.
assert(Si:has_word h2(strlit "si")si)by(unfold has_word;rewrite Loc;exact Si0).
assert(Obj:memory h2 si=Word pl)by(rewrite Mem;exact O).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(raw_header_source start st C Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold has_word in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(payload_header_binding_entry start en3 C En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(unique_header_binding_state start h3 h2 C To3 To2)as ->.
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ C _ _ To2) Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold has_word in Si3;cbn[set_locals locals]in Si3;injection Si3 as E3;subst si3.
unfold gas_cell in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(header_binding_raw input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
clear - G' Room Gap Limit;lia.
Qed.
End Qz355c.

Module Qz355d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz1 Qz1c83 Qz46b Qz31f Qz7e Qz3552 Qz19b Qz5 Qz100d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.
Import extra.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Definition sender_operand:exp 64:=Var Local(strlit "sender").
Definition fee_operand:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)]).
Definition credit_amount name:exp 64:=
panLang.RStruct[RField 1(Var Local(strlit name));RField 2(Var Local(strlit name));
RField 3(Var Local(strlit name));RField 4(Var Local(strlit name))].
Local Example credit_sites:
collect_sites ether_mark message_continuation=
[ether_call[sender_operand;credit_amount "gra"];ether_call[fee_operand;credit_amount "tf"]].
Proof. vm_compute;reflexivity. Qed.

Lemma credit_operand {F}(s:state 64 F) e amt ps sh (P:word 64->Prop):
code s=guest_table ->
Qz7e.entry_call s(strlit "create_ether")[e;amt]credit_body ps sh ->
(forall key,eval s e=Some(ValWord key) ->P key) ->
exists key,has_word (set_locals ps(dec_clock s))(strlit "addr")key /\P key.
Proof.
intros C (vs & Args & L & _) Provide.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s e)as[v|]eqn:V;[|discriminate Args].
destruct(eval s amt)as[w|]eqn:W;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Test in L;[injection L as Eps Er;subst ps sh|discriminate L].
apply Bool.andb_true_iff in Test as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys Shape Tail];subst x y xs ys.
destruct v as[[key]|fs|ty fs];try discriminate Shape.
exists key;exact(conj eq_refl (Provide key eq_refl)).
Qed.
End Qz355d.

Module Qz355e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz1 Qz1c83 Qz46b Qz31f Qz7e Qz3552 Qz19b Qz5 Qz100d.
Import Qz355d Qz93e Qz101c Qz51.
Import Qz256b Qz2221.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.
Import extra.

Local Definition sender_site:=ether_call[sender_operand;credit_amount "gra"].

Local Definition second_sender(p:prog 64):bool:=
match p with
|Seq _ (Seq (Call _ f (Var Local k::_)) _)=>bool_decide(f=strlit "create_ether") &&bool_decide(k=strlit "sender")
|_=>false end.

Local Example sender_order:collect_sites second_sender message_continuation=[].
Proof. vm_compute;reflexivity. Qed.

Lemma sender_first {F}(s v:state 64 F)args next rest:
lreach message_continuation s(Seq (ether_call args)(Seq (ether_call next)rest))v ->
sender_site<>ether_call next.
Proof.
intros Site Eq;unfold sender_site,ether_call in Eq;injection Eq as <-.
pose proof(Qz1c83.selected_lexical_site _ _ _ _ _ Site
(eq_refl:second_sender(Seq(ether_call args)(Seq sender_site rest))=true))as InSite.
rewrite sender_order in InSite;contradiction.
Qed.




Definition credit_address {F}(s:state 64 F)(key:word 64):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
w2n key+27<=w2n bs+80 \/exists msg fence first,reserved_address_key s bs tx msg fence first key.
End Qz355e.

Module Qz355f.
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
Import alignment.
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import Qz973 Qz2a0 Qz21ed Qzfd7 Qzdb Qz2f5 Qz516 Qz437 Qz19ac Qz21f4 Qz22 Qz31c Qz220e Qz17 Qz60f Qz19d Qz7e Qzc7f Qz355c Qz10dc Qz355d Qz355e Qz1a3 Qz5 Qz1d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2dce Qz2212 Qz2ff.
Definition fee_history {F}(start:state 64 F) lower:=
kloop_word start lower /\ returning_environment_word start lower.

Definition fee_word_from_entry {F}(en u:state 64 F):=
forall env,FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->
gas_cell u env 32=gas_cell en env 32.
End Qz355f.

Module Qz3560.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4be Qz4bf Qz17 Qz2d68 Qz3a5 Qz19d Qz7e Qz2dad Qz355f Qz10f1 Qz19b Qz1a3 Qz5 Qz1d Qz19a9 Qz1a2 Qz173e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.

Local Example settled_scope:route_root_checks [binding_tail](decl_name "used_before_refund")tx_body=true.
Proof. vm_compute;reflexivity. Qed.

Definition fee_at_message {F}(start en site:state 64 F) bo arr pl rows n bs ws:=
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site /\
ordinary_environment_at_message start site bo arr pl rows n bs ws /\
block_environment_rows site bs bo /\fee_word_from_entry en site.

Lemma fee_origin {F}(start en s:state 64 F)lower:
mapped start ->reached Qz1d.entry_call start tx_body en ->
reached tx_body en message_continuation s ->lower<=clock s ->
exists site ls ret val,
reached tx_body en invoke_message site /\lower+1<=clock site /\
Qz7e.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
evaluate(message_wrapper,set_locals ls(dec_clock site))=(Some(panSem.Return val),ret) /\
lower<=clock ret /\s=set_var(strlit "out")val(set_locals(locals site)ret).
Proof.
intros M R Site Time.
destruct(recover_relative_route _ _ _ _ _ _ _ _ settled_output_route settled_scope (proj1 M) R Site)
as(c & At & q & u & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ R At))as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ c u settled_output_route C Edge)
as(pc & ls & rt & val & z & Entry & Returned & ->).
pose proof Entry as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate Look].
pose proof(evaluate_clock _ _ _ _ Returned)as T;change(clock z<=clock c-1)in T;change(lower<=clock z)in Time.
exists c,ls,z,val;split;[exact At|split;[lia|exact(conj Entry(conj Returned(conj Time eq_refl)))]].
Qed.
End Qz3560.

Module Qz3561.
Import Qz354f.
Import Qz3297.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import ffi.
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
Import ListNotations.

Import Qzc7e Qzdb Qz1 Qz350d Qz436 Qz46 Qz22 Qz39b Qz17 Qz2ff Qz60f Qz7e Qz3550 Qz355a Qz355b Qz10e8 Qz1b4d Qz19b Qz1a3 Qz5 Qz1d Qz162 Qz3289 Qz1a2 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.







Import Qz355f Qz3560.
End Qz3561.

Module Qz3562.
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
Import Qzce4 Qzcdb Qzfd7 Qzdb Qz3 Qz2f5 Qz350d Qz14f7 Qzce6 Qzd5c Qz46 Qz22 Qz31c Qz2a17 Qz19ab Qz17 Qz2dd6 Qz2ff Qz60f Qz19d Qz7e Qz50 Qz10dc Qz1a3 Qz5 Qz1d Qz29f2 Qz29fa Qz5f5 Qz2d6b Qz2dd9.
Import Qz1f54 Qzce5.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition receipt_system_writers(start:state 64 HostMemory.HostMemory)lower bo:=
forall call u ls fin rv args,let sys:=set_locals ls(dec_clock u) in
((call=beacon_call /\reached Qz1d.entry_call start beacon_call_site u) \/
(call=history_call /\ exists b z,reached Qz1d.entry_call start beacon_call_site b /\
evaluate(beacon_call,b)=(None,z) /\reached first_system_site b history_call_site u /\
state_frame u=state_frame z /\clock u<=clock z)) ->
call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args ->
system_call_entry args u sys ->
reached Qz1d.entry_call start call u ->reached call u body sys ->
state_frame sys=state_frame u ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
pm_callbacks start sys lower(bo+n2w 32)%w /\
forall v w,reached body sys system_incorporate_then_mark v ->
evaluate(system_incorporate_call,v)=(None,w) ->gas_cell w bo 32=gas_cell v bo 32.
End Qz3562.

Module Qz3563.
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
Import panLang.
Import extra.
Import Qz1843 Qz2c8 Qz29d Qz154e Qzdb Qz2f5 Qz1 Qz751 Qz17f5 Qz436 Qz248 Qz22 Qz1bd5 Qzd57 Qz891 Qz191 Qz17 Qz9e3 Qz942 Qz1736 Qz1870 Qz1819 Qz188d Qz1873 Qz18d2 Qz1562 Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz329d Qz353f Qz329f Qz3541 Qz1a3 Qz5 Qz67b Qzd2f Qz1d Qz9ec Qz162 Qz1a2.
Open Scope N_scope.
Local Definition edit_cut:=before_mark environment_mark second_account_tail.
Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(Qz942.callees edit_cut).
Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.
Lemma edit_world_check:
List.forallb(Qz2f5.entry_ok (strlit "ws") edit_member)(functions guestAst)=true /\
keeps_key (strlit "ws") edit_member edit_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Lemma edit_world_count {F}(e site:state 64 F):
code e=guest_table ->caller_path environment_mark environment_allocation site second_account_tail e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(run_keeps_key _ _ (proj1 edit_world_check)(edit_cut,e) C (proj2 edit_world_check) _ t Run).
Qed.

Theorem admission_edit_cache input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let base:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned base key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
sender_edits_journal start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
storage_root_cells tx storage s ->fee_links tx log s ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->witness_cache_after_workspaces start world) ->
admission_cache s bs pl rows n bo arr tx log buf ->
admission_cache e bs pl rows n bo arr tx log buf /\fee_links tx log e.
Proof.
intros base D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
LowJ EndJ Edits Layout Scan Root Links Work (world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & (digits & Hp & Dig) & nib & K & Nib).
assert(Digits:digit_workspace_before start world).
{ intros w Hw;unfold heap_ptr_at in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;exact Dig. }
set(regions:=admission_regions bs world item base).
assert(Cover:forall b len,regions b len ->w2n world<=w2n b).
{ pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
intros b len [[[_ High]|[-> ->]]|[(-> & _)|(Seg & _)]];try lia.
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price Site)))as Cs.
destruct(admission_edit_tracked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Query Sender Above
ltac:(intros en w At W NB b len O;rewrite(output_descendant_nibble_origin input ctxt s0 k out en _ D Out At)in W;change(FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord w))in W;rewrite K in W;
injection W as <-;specialize(Cover b len O);lia)
ltac:(intros u v rv At _ _ Run _ b len x O InX;apply(initialized_blob_words input ctxt s0 k u v world rv D Digits
(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price At))Run);specialize(Cover b len O);unfold contained_word in InX;lia)
ltac:(lia) EndJ
ltac:(intros balance u v r R JU Arg ((Active & Ext & Apart) & Su & Ru) Run Time LogEnd Words;
refine(Edits out price u v balance r bs pl rows n bo arr tx log buf cell dir floor key storage Out Price R Bo JU
_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Arg _ Su Above Ru Run Time LowJ LogEnd);
[intros en w At W NB b len [[_ Hi]|[-> ->]];lia|
split;[exact Active|split;[intros h H b len O;exact(Ext h H b len (or_introl O))|
intros h old fresh H Bl Tr Gr q I b len x k0 O;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(or_introl O))]]])
(conj(admission_region_layout s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)(conj Scan Root)) Links)
as((Le & _) & Result & Keep).
split;[|exact Result].
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Run & Fr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(admission_region_cache s e bs pl rows n bo arr tx log buf world item base Low ltac:(lia) Cache Place Gap
(edit_world_count s e Cs Path) _ _ Le Keep).
- rewrite <-(f_equal memaddrs Fr:memaddrs last=memaddrs e);exact Dom.
- rewrite <-(f_equal be Fr:be last=be e);exact Byte.
Qed.
End Qz3563.

Module Qz3564.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3056 Qz18a0 Qz3057 Qz2f9 Qz29d Qzd95 Qz154e Qz3 Qz1 Qz2d0e Qz436 Qzdf8 Qz22 Qz186f Qz191 Qz17 Qz1736 Qz186c Qz1870 Qz1819 Qz187d Qz1562 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz32a0 Qzc2c Qz1a3 Qz5 Qz1880 Qz1d Qz9ec Qz1a2 Qz1c8 Qz1012 Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Local Abbreviation mark:=(binding_name "sender").
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Theorem admission_sender_cached_tail input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
has_word s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows s tx h ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links s ->exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word next(strlit "sender")key /\sender_read_before_edit next tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\caller_table_links next /\
(w2n bs<=w2n log ->located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start next bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct ProofBatch0123.Qz3057.account_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite ProofBatch0123.Qz3057.account_binding_shape in Sub,Seen.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(reached_return_time _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qzdf8.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qzdf8.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:sender_empty_rows en tx h).
{ apply(sender_empty_rows_frame s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(first_account_marked_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:caller_table_links en).
{ apply(caller_table_links_frame seen en eq_refl).
exact(caller_table_links_data s seen Data (reached_domain _ _ _ _ Seen)
(Qzdf8.reached_byte_order _ _ _ _ Seen) Links). }
destruct(admission_account_links input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|split;[exact(caller_table_links_frame mid q eq_refl Keep)|]].
2:{ intros Log Cache.
pose proof(located_cache_data start s seen bs pl rows n bo arr tx log buf c dir floor Ms Data
(reached_domain _ _ _ _ Seen)(Qzdf8.reached_byte_order _ _ _ _ Seen) Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en mid lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo SB Floor Log Cell Buf KeyFit
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Q Name Ls Ce Get ltac:(cbn in Time;lia) Lc). }
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Qz3564.

Module Qz3565.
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
Import panLang.
Import extra.
Import Qzdf9 Qz16a0 Qz29d Qz154e Qz156a Qz3 Qz2f5 Qz17f5 Qz1bd5 Qz17 Qz942 Qz1736 Qz187e Qz1889 Qz1870 Qz1819 Qz147d Qz14f4 Qz19d Qz7e Qz329f Qz32a0 Qz1a3 Qz5 Qz67b Qzd2f Qz1d Qz9ec Qz162.
Open Scope N_scope.
Local Definition suffix_cut:=Qz187e.checked_account_tail.
Local Definition suffix_calls:=Eval vm_compute in fwd_iter 22(Qz942.callees suffix_cut).
Local Definition suffix_member f:=List.existsb(fun g=>bool_decide(f=g))suffix_calls.
Lemma suffix_world_check:
List.forallb(Qz2f5.entry_ok (strlit "ws") suffix_member)(functions guestAst)=true /\
keeps_key (strlit "ws") suffix_member suffix_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.

Theorem suffix_located_cache input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let base:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out suffix_cut s ->
w2n bs<=floor ->w2n bs<=w2n log ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(suffix_cut,s)=(Some(panSem.Return rv),t) ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros base D start Out Site Floor Log Cell Buf Early End Layout Scan Run
(Work & world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & (digits & Hp & Dig) & _).
assert(Digits:digit_workspace_before start world).
{ intros w Hw;unfold heap_ptr_at in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;exact Dig. }
set(regions:=admission_regions bs world item base).
set(saved:=admission_regions bs world item(fun _ _=>False)).
set(watch:=fun u:state 64 HostMemory.HostMemory=>forall b len a,saved b len ->contained_word b len a ->memory u a=memory s a).
assert(Sub:forall b len,saved b len ->regions b len)by(intros b len [Bad|R];[contradiction|right;exact R]).
assert(Code:forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->contained_word b len a ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v).
{ intros u v r Here _ L Prev _ Keep b len a R W.
rewrite(Keep b len a (Sub b len R)W);[exact(Prev b len a R W)|].
destruct(output_storage_key_binding input ctxt s0 k out _ u D Out Here)as(block & Name & Key).
destruct L as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ u _ _ D Out Here Bs Key).
destruct R as[Bad|[(-> & ->)|(_ & Later)]];[contradiction| |];unfold contained_word in W;lia. }
assert(Price:forall u v r,reached suffix_cut s blob_price_body u ->
evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Here Exec _ _ Prev b len a R W.
rewrite(initialized_blob_words input ctxt s0 k u v world r D Digits
(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))Exec a);[exact(Prev b len a R W)|].
destruct Cache as(_ & _ & _ & Room & Ready).
destruct R as[Bad|[(-> & _)|(Seg & _)]];[contradiction|unfold contained_word in W;lia|].
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);unfold contained_word in W;lia. }
destruct(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End ltac:(intro H;left;left;split;[apply Qzdf9.active_key_region|exact H])
ltac:(intros u v E Prev b len a R W;rewrite E;exact(Prev b len a R W)) Code Price Run
(conj(admission_region_layout s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
(conj Scan(fun _ _ _ _ _=>eq_refl))))as((Active & Ext & Apart) & _ & Keep).
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _
(reached_trans _ _ _ _ _ _ Out Site))as Cs.
pose proof(run_keeps_key _ _ (proj1 suffix_world_check)(suffix_cut,s) Cs (proj2 suffix_world_check) _ t Run)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[rewrite Gl;exact Work|].
refine(admission_region_cache s t bs pl rows n bo arr tx log buf world item (fun _ _=>False) Low Log Cache Place Gap Gl Dom Byte _
(fun b len a R W _=>Keep b len a R W)).
split;[exact Active|split].
- intros h H b len R;exact(Ext h H b len(Sub b len R)).
- intros h old fresh H Bl Tr Gr q I b len x k0 R;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(Sub b len R)).
Qed.
End Qz3565.

Module Qz3566.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qz3529 Qz29d Qz17dc Qz154e Qz3 Qz1 Qz751 Qz436 Qz31c Qz191 Qz1736 Qz188a Qz1870 Qz1819 Qz187d Qz1562 Qz60f Qz19d Qz7e Qz50 Qz3564 Qz32a0 Qz3565 Qz1a3 Qz5 Qz1d Qz1820 Qz9ec Qz1a2 Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Local Abbreviation mark:=(binding_name "sender").
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Theorem price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
has_word p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows p tx h ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links p ->exists bound,child_run admission_binding p after_check bound /\caller_path environment_mark environment_allocation e after_check bound /\

caller_table_links bound /\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Qz188a.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qz188a.check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_cached_tail input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P Out Here Run ltac:(lia) SB Floor ltac:(lia) Low Buf ltac:(lia) Se Al HKey Empty Q Lp Ce (caller_table_links_frame p en eq_refl Links))
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm & Live & FirstCache).
pose proof Empty as(_ & Htx & _).
destruct(linked_admission_suffix input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Low Buf Code Tx Al ltac:(lia) End (conj Lm(conj Cm Live)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].

split;[exact(caller_table_links_frame last bound Final Sz)|].
intros Log Cache.
change(located_cache start(state_frame z)bs pl rows n bo arr tx log buf).
rewrite Final.
exact(suffix_located_cache input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Log Low Buf Code Tx Lm Cm End (FirstCache Log Cache)).
Qed.
End Qz3566.

Module Qz3567.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3056 Qz18a0 Qz3057 Qz2f9 Qz29d Qz17dc Qzb38 Qz154e Qzdb Qz3 Qz1 Qz161 Qz751 Qz436 Qzdf8 Qz22 Qz31c Qz191 Qz17 Qz1736 Qz188c Qz186c Qz1870 Qz1819 Qz188d Qz1873 Qz146f Qz1562 Qz2ff Qz60f Qz7e Qz32a0 Qz1a3 Qz5 Qz1d Qz1820 Qz9ec Qz1a2 Qz1012 Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Theorem second_account_cached_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out after_check p ->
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
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf) /\
(forall storage,w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Qz188d.shape_checks as(First & Pure & Slots & Shape).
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
(Qzdf8.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(caller_table_links_data p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qzdf8.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Links)as Live.
destruct(admission_account_links input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce (caller_table_links_frame s en eq_refl Live) Q Name Run ltac:(lia))as(Lz & Cz & LinksZ).

split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(caller_table_links_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) eq_refl LinksZ)|]]].
split.
- intros Log Cache.
pose proof(located_cache_data start p s bs pl rows n bo arr tx log buf c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qzdf8.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out Here Nib Nlo SB ltac:(lia) Log Low Buf ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Q Name Ls Ce Run ltac:(lia) Lc).
- intros storage Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee).
Qed.
End Qz3567.

Module Qz3568.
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
Import Qzd6a Qz352e Qz2dd1 Qzfd7 Qz29d Qzd59 Qzd62 Qz17dc Qz2f5 Qz1 Qz437 Qz751 Qz2d09 Qz46b Qz22 Qz31c Qz99a Qz99b Qz191 Qz17 Qz2cff Qz2d0a Qz1870 Qz1819 Qz2ce9 Qz187d Qz147d Qz60f Qz2d10 Qz1565 Qz19d Qz996 Qz7e Qz329d Qz353f Qz3540 Qz3563 Qz3541 Qz32a0 Qz3566 Qz3567 Qz1a3 Qz5 Qz220b Qz1d Qz1a2 Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Theorem admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->

caller_table_links p ->sender_edits_journal start lower ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf) ->
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
located_cache start e bs pl rows n bo arr tx log buf /\fee_links tx log e.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Head Tail PriceLinks Edits SeedCache.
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
assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0116.Qz2ce9.admission_after_output as(Closed & Allowed & Bad).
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

destruct(price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs PriceLinks)
as(bound & Edge0 & _ & Links & PriceCache).
assert(E:bound0=bound)by exact(price_child_unique p bound0 bound (path_code _ _ (proj1 M) _ _ Rp) Edge Edge0).
subst bound0.
destruct(second_account_cached_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Fit Q Sb Lb Cb Links)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupCache & LookupStorage).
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

destruct(LookupCache ltac:(lia) (PriceCache ltac:(lia) (SeedCache tx log buf Journal Name Group)))as(Work & Cache).
destruct(admission_edit_cache input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order ltac:(lia) ltac:(lia) Edits Lq Cq Eq (conj Mq Old) Work Cache)
as(Result & Live).
exists tx,log,buf;split.
- destruct Result as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Te & _) & _);exact Te.
- refine(conj(proj1(Names _ _ (cut_path_reaches _ _ _ _ _ Tail)))(conj (conj _ Result) Live)).
intros w W;apply Work;rewrite <- (edit_world_count q e (path_code _ _ (path_code _ _ (proj1 M) _ _ Rp) _ _ Second) Final);exact W.
Qed.
End Qz3568.

Module Qz3569.
Import Qz1a2 Qz1a3.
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
Import HostMemory.
Import Qzd6b Qzde7 Qz1cba Qz1f40 Qz262a Qz2c8 Qzd62 Qz15b5 Qz17dc Qz2f5 Qz751 Qz17f5 Qz436 Qz248 Qzd57 Qz2776 Qz191 Qz17 Qz942 Qz1736 Qz17fc Qz14f4 Qz1565 Qz19d Qz7e Qz3297 Qz329b Qz329c Qzd77 Qz19b Qz5 Qz67b Qz9fd Qz1d Qz1820 Qz9ec Qz162 Qz1852 Qzc31.
Open Scope N_scope.

Import Qz329d Qz32a3 Qz189b Qzd6a Qz184f Qz6b5 Qzc2d Qzc30 Qz1444 Qzd66 Qzd60 Qz1433 Qz1443 Qz39b Qz12f9 Qz50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem warming_entry_cache (start e site:S)bs arr:
code e=guest_table ->caller_path process_message_binding invoke_message site environment_allocation e ->
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) ->
warming_state_frame e site ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
entry_cache start e bs arr ->entry_cache start site bs arr.
Proof.
intros Code Tail Rows ((h & top & H & Ptr & Grow) & _ & Dom & Byte & _) Keep
(hp & world & item & P & Work & Cache & Place & Gap).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit e h world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
specialize Keep with (h:=h).
exists top,world,item;refine(conj Ptr(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame e site h top world item Cache (proj1 Grow) (warm_world_count e site Code Tail) Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_ & _ & B).
apply(Keep a H);unfold contained_word in Cell;[|lia].
destruct Seg as[(-> & _)|Sg];[lia|].
destruct Cache as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Sg);lia.
- apply(placed_cache_frame e site h world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- intros b len Seg;destruct(Gap b len Seg)as[Old|[New Sep]];[now left|right;split;[exact New|]].
exact(Rows _ Sep).
Qed.

Import Qzbe8 Qzbe9 Qzfe2 Qzb19 Qz2f4 Qz354f Qz3297.
End Qz3569.

Module Qz356a.
Import Qz2ff.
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
Import Qz352e Qz2dd1 Qz352f Qzfd7 Qz29d Qzd59 Qz17dc Qz154e Qz3 Qz2f5 Qz1 Qz437 Qz751 Qz436 Qz2d09 Qz46b Qz22 Qz31c Qz99a Qzd57 Qz99b Qz191 Qz17 Qz9e3 Qz1736 Qz2cff Qz2d0a Qz1870 Qz1819 Qz2ce9 Qz187d Qz1873 Qz147d Qz1562 Qz60f Qz2d10 Qz1565 Qz19d Qz996 Qz7e Qz353f Qz3540 Qz1a3 Qz5 Qz67b Qz21f6 Qz220b Qz1d Qz9ec Qz1a2 Qz189c.
Import Qz3297.
Open Scope N_scope.
Import Qz32a0 Qz3568 Qz329d Qz354e Qz3549 Qz354d Qz3524 Qz1158 Qzd6a Qzd62.


Import Qz32a1 Qz32a2 Qz32a3 Qz1cba Qzc31 Qz9fd Qz1444 Qz10b9 Qz3285 Qzd63.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma located_entry_cache (start e:S) bs pl rows n bo arr tx log buf:
located_cache start e bs pl rows n bo arr tx log buf ->entry_cache start e bs arr.
Proof.
intros (Work & world & item & Low & Cache & Place & Gap &
(hp & old & fresh & H & _ & _ & _ & Fit & _ & _ & Block & Tx & _ & Group & _) & _ & Apart).
exists hp,world,item;refine(conj H(conj (Work world(proj1 Cache))(conj _(conj Place _)))).
- exact(cache_regions_frame e e tx hp world item Cache ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- intros b len Seg;destruct(proj2(proj2(Gap b len Seg)))as[Early|Late];[now left|right;split;[exact Late|]].
intros top xs Slots Ready r In c k Sg.
assert(Eq:xs=old).
{ apply(bound_instance_list_unique e top hp bs _ xs old Slots Block Ready).
intros q I;exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl I)))). }
subst xs;exact(Apart hp old fresh H Block Tx Group r (in_or_app _ _ _ (or_introl In)) b len c k (or_intror Seg) Sg).
Qed.

Theorem indexed_entry_to_environment input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->entry_cache start pre bs arr ->
entry_cache start e bs arr /\
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Path Index Cache.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof Path as(Root & Fresh & Route & Cut & _ & _ & _ & _ & _ & (cell & InC) & _ & (_ & Cats) & _).
assert(At:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock pre)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(observed_block_allocation _ _ start pre lower ProofBatch0128.Qz3285.transaction_output_observer M Base U P Root Time)
as(other & init & Bo & Init & Ptr0 & To).
pose proof(admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells M Base U P Path Index)as LiveIndex.
destruct(admission_price_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path LiveIndex)
as(p & Head & Tail & Tp & Live).
pose proof(fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p D U P Path
(fun tx log buf J Name Active=>prior_cache_allocate start pre m lower bs pl rows n bo arr tx log buf M Base U P At Time Fresh
(catalog_entry_prior input ctxt s0 k init _ pre bs bo arr pl rows n cell log D Init To (Cats cell InC) J Cache) Active)
Head Tail Tp Live)as Price.
destruct(admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p
D U P Path Head Tail Live (sender_edits_from_writes input ctxt s0 k lower D U P sender_write_history) Price)
as(tx & log & buf & Ts & J & Located & _).
split;[|exists tx,log,buf;exact(conj Ts(conj J(proj2 Located)))].
exact(located_entry_cache start e bs pl rows n bo arr tx log buf Located).
Qed.

Import Qz3569 Qz354f Qz184f Qz1820 Qz15b5 Qz189b Qz19b.

Definition admission_links (start:S) lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs.

Definition admission_packet (start site:S) lower bs :=
exists e pl rows n bo arr tx log buf,admission_route start site e lower /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.

Definition admitted_invocation (start en site:S)lower bs arr:=
(exists e,indexed_admission start site e lower) /\
(admission_links start lower ->entry_cache start en bs arr ->entry_cache start site bs arr /\admission_packet start site lower bs).

Theorem admission_cache_at_invocation input ctxt s0 k en m e site first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_index_path start en m e first lower bs pl rows n bo arr ws cells ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
admission_route start site e lower ->
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) ->
admitted_invocation start en site lower bs arr.
Proof.
intros D start U P Index Path Via Rows.
split.
{ exists e;split;[exact Via|exists en,m,first,bs,pl,rows,n,bo,arr,ws,cells;exact Index]. }
intros Links Cache.
destruct(indexed_entry_to_environment input ctxt s0 k en m e first lower bs pl rows n bo arr ws cells
D U P Index (Links en m e first bs pl rows n bo arr ws cells Index) Cache)as(Ready & tx & log & buf & Ts & J & Layout).
split.
2:{ exists e,pl,rows,n,bo,arr,tx,log,buf;split;[exact Via|].
destruct Via as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Keys) & _).
rewrite (Keys (strlit "ts")(or_introl eq_refl)),
(Keys (strlit "journal")(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
exact(conj Ts(conj J Layout)). }
destruct Index as(R & Fresh & PathE & _).
assert(First:first_before environment_mark process_message_binding(transaction_after_fresh false)=Some environment_allocation)
by(vm_compute;reflexivity).
destruct(split_caller_path environment_mark process_message_binding _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Head PathE)as ->.
destruct Via as(_ & _ & _ & _ & _ & _ & _ & _ & Frame & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Fresh (path_mapped _ _ _ _ M R))as Mm.
exact(warming_entry_cache start e site bs arr (path_code _ _ (proj1 Mm) _ _ (cut_path_reaches _ _ _ _ _ PathE)) Tail Rows Frame Keep Ready).
Qed.
End Qz356a.

Module Qz356b.
Import Qz354f.
Import Qz3297.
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
Import Qz2ff Qz2d55 Qz1a3 Qz46 Qz4da Qz181c Qz181b Qzfdc Qz2206 Qzfd7 Qz2f5 Qzdb Qz249.
Import Qzcdb Qz1c7 Qz17dc Qz1 Qz14f7 Qz437 Qz751 Qz184d Qz1853 Qz436 Qz2d6a Qz2d21 Qz2d20 Qz22 Qz31c Qzd57 Qz2776 Qz198c Qz2d5f Qz191 Qz17 Qz2d0a Qz19a3 Qz60f Qz1565 Qz996 Qz7e Qz184b Qz19b Qz5 Qz1d Qz9ec Qz162 Qz1a2 Qz173e Qz1ad2 Qz189a Qz2d06 Qz2d05 Qz1fea Qz4b.
Import Qz3294 Qz184e Qz1837.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz3560 Qz2dcc Qz19a9.
Import Qz356a.
Theorem receipt_invocation_catalog input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall en sc,reached Qz1d.entry_call start tx_body en ->reached tx_body en invoke_message sc ->lower<=clock sc ->
admitted_invocation start en sc lower bs arr /\
(88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->
block_environment_rows en bs bo ->fee_at_message start en sc bo arr pl rows n bs ws) /\
inv sc /\warmed_catalog_range start sc bo arr pl rows n bs ws bo /\
(FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
w2n(block_key_address bs)+52<=w2n bo ->gas_cell sc bo 32=gas_cell en bo 32).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
assert(EnvS:forall pre mid e,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower).
{ intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
}
intros en sc Ren Visit TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct receipt_index_checks as(Ex & Check & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _ (proj1(path_mapped _ _ _ _ M Ren)) Visit eq_refl)as Way.
rewrite tx_body_split in Way.
destruct(caller_path_seq_inv _ _ _ _ _ _ Way route_mark_tx_body)as(mid & Fresh & Route).
pose proof(caller_path_retag transaction_route_mark process_message_binding _ _ _ _ Route binding_invoke retag_prop)as Path.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(_ & InvSite & _ & e & PathE & TimeE & FrameE & _ & Older & RowFrame & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
split.
{ destruct(initialized_beacon_spans input ctxt s0 k b lower D U P TimeB Beacon)as(other & hdr & block & count & _ & _ & Sp & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
assert(Fsite:reached Qz1d.entry_call start Qz996.fresh_tx_call en)
by(eapply reached_child;[exact Ren|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en mid lower bs pl rows n bo arr ws M B U P
ltac:(lia) Fsite Fresh (proj2 Ien ws eq_refl) Rows)as(Keep & Gap).
refine(admission_cache_at_invocation input ctxt s0 k en mid e sc first lower bs pl rows n bo arr ws (fun c=>c=ws)
D U P _ Path _ RowFrame).
{
assert(LowCell:forall c,c=ws ->w2n c+8<=w2n bs)by(intros c ->;exact Low).
exact(conj Ren(conj Fresh(conj PathE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed(conj Sp
(conj (ex_intro _ ws eq_refl)(conj LowCell(conj Ien(conj (eq_trans Keep Word) Gap))))))))))))). }
exists en,mid;refine(conj Ren(conj Fresh(conj PathE(conj Path(conj TimeE(conj _ (conj FrameE Older))))))).
exact(admission_heap_at_environment input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Ren Fresh PathE TimeE Mf Catalog Receipt Seed Sp Low Ien (eq_trans Keep Word) Gap). }
split.
{ intros Bs88 KeyLo KeyBound Gap.
destruct(guarded_beneficiary_environment_reach input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init (fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge Bs88 KeyLo KeyBound BoArr Gap)
as(GapE & Interval & env & hp & KeepE & Floor & Fit & Hp & _ & Loc).
split;[exact InvSite|split;[split|split]].
- exact(Cat (block_key_address bs) ltac:(lia) ltac:(lia)
(conj(lowered_interval_protected e bs pl rows n bo arr Interval)(conj RS IR))Cnt ws eq_refl).
- exact(proj2(proj2(Loc _ _ Visit))).
- exact(RowFrame _ GapE).
- intros other Named;rewrite(proj1(Loc _ _ (reached_root _ _)))in Named;injection Named as <-.
exact(eq_trans(Older _ _ Hp Floor Fit)KeepE). }
split;[exact InvSite|].
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|].
intros Bo Key.
destruct(guarded_environment_layout_reach input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init (fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(_ & _ & Kept & _).
assert(Re:reached tx_body en environment_allocation e).
{ rewrite tx_body_split;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ PathE)].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(block_record_above_sponge _ _ start e lower environment_after_block M B U P
(reached_trans _ _ _ _ _ _ Ren Re) TimeE)as(out & hp & NameE & Hp & Front & Floor).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Men)
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) Re)),Bo in NameE;injection NameE as <-.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & _ & Rcs & End & _).
assert(Offset:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
unfold gas_cell;rewrite(Older hp (bo+n2w 32)%w Hp ltac:(lia) ltac:(lia));apply Kept;lia.
Qed.
End Qz356b.

Module Qz356c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz14f7 Qz14f5 Qz173a Qzd46 Qz173b Qzd22 Qzd20 Qz1c7 Qz1a2 Qz93e Qzdb Qz162 Qz46 Qz1 Qz2ff Qz17 Qz1d Qz5 Qz3 Qz19d Qz7e Qz1a3 Qz31c Qz60f Qz9ff Qza01 Qzd5c Qzd24 Qz40a Qz12f1 Qz14f3 Qz14be Qz14ef Qz50 Qzd02 Qz684 Qz8c Qz9b4 Qz431 Qzce6 Qzce5 Qzce4 Qz996.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz184e Qz14f5 Qz184f Qz1822 Qz6b5 Qzc2d Qz1444 Qz9fd Qzd66 Qzd60 Qz1433 Qz1443 Qz67b Qz39b.

Import Qzefa Qz1305 Qz1158 Qze58 Qz9f7 Qzdea Qze55 Qz6b0 Qzefd Qzd64 Qz889 Qzc30.
Import lemmas.
Lemma sparse_block_index {F}(s t:state 64 F)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->heap_ptr_at t top ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->block_words_frame s t hp bs ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros((_ & PlLo & PlEnd & _) & _ & Ix & _) H T Grow Dom Byte Keep (h1 & item & P & (D & Cell) & R & W).
destruct Ix as(h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _).
unfold heap_ptr_at in H,Ptr,P;rewrite H in Ptr,P;injection Ptr as <-;injection P as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Bind In)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q items)by(rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q).
{ apply(reusable_address_unique s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[account_index_table record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact T|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold gas_cell in *;rewrite Keep;[exact Cell| | |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp top q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len x Seg [L End].
pose proof(instance_span s hp q b len Fresh Seg)as(Lower & Roof).
pose proof(Apart bs 80 b len (or_introl(conj eq_refl eq_refl)) Seg)as A.
pose proof(proj1 Fresh);unfold segment_apart in A;unfold sourceBase in *;apply Keep;lia.
Qed.
End Qz356c.

Module Qz356d.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz1d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e Qz1740.
Open Scope N_scope.

Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.


Import Qzcdb Qzce4 Qz19a8 Qz19a9 Qz356c Qz1158 Qz9b5.
Import finite_map.

Import Qzce6 Qzc7f Qz52 Qz1877 Qz2dd5 Qz248 Qz51 Qzcdb Qzce5 Qz2d6c Qz17dc Qz191.
Import string.
Import mlstring.
Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

(* history_tail_effects with a state_frame-invariant predicate (as loop_prefix_frames). *)

Theorem catalog_prefix_actual (start b initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws (Q:state 64 HostMemory.HostMemory->Prop):
let J:=fun s=>mapped s /\prior_withdrawal_catalog s bo arr pl rows n bs ws /\Q s in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
(forall u v,reached Qz1d.entry_call start Qz996.fresh_tx_call u ->
lower<=clock u ->evaluate(Qz996.fresh_tx_call,u)=(None,v) ->
prior_withdrawal_catalog u bo arr pl rows n bs ws ->Q u ->Q v) ->
(forall u v,mapped u ->evaluate(history_ancestor_call,u)=(None,v) ->
prior_withdrawal_catalog u bo arr pl rows n bs ws ->Q u ->Q v) ->
reached Qz1d.entry_call start beacon_call_site b ->J b ->
(forall bret,evaluate(beacon_call,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached first_system_site b history_call_site h ->
(exists z,evaluate(beacon_call,b)=(None,z) /\clock h<=clock z /\state_frame h=state_frame z) ->
evaluate(history_call,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->J initial.
Proof.
intros J M B U P Frame Fresh Anc R Jb BeaconJ HistJ Site Time.
assert(Same:forall u v,state_frame v=state_frame u ->J u ->J v).
{ intros u v E (Mu & C & G);split;[change(mapped(state_frame v));now rewrite E|split].
- exact(prior_withdrawal_catalog_frame u v bo arr pl rows n bs ws Mu E C).
- exact(Frame u v E G). }
destruct(systems_before_loop start initial M Site)as(b0 & At & Path).
assert(E0:b0=b)by(exact(unique_beacon_call_state start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration block_tx_spine _ initial bret(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site)eq_refl NextB)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:state_frame h=state_frame(set_var(strlit "lasth")val bret)).
{ exact(read_only_observation(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(BeaconJ bret Beacon ltac:(lia) Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh (ex_intro _ bret (conj Beacon(conj (ltac:(lia):clock h<=clock bret) SF))) Run ltac:(lia) Jh)as Jhret.
refine(proj2(history_tail_effects_sf _ b initial _ _ _ J Same _ Tail history_tail_checked(path_code _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as(Mu & C & G);split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split].
+ exact(fresh_call_prior_withdrawal_catalog start u v lower bo arr pl rows n bs ws M B U P ltac:(lia) Visit Run1 C).
+ exact(Fresh u v Visit ltac:(lia) Run1 C G).
- destruct Old as(Mu & C & G);split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split].
+ exact(history_ancestor_preserves_catalog u v bo arr pl rows n bs ws Mu Run1 C).
+ exact(Anc u v Mu Run1 C G).
Qed.
End Qz356d.

Module Qz356e.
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
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz262e Qzcdb Qz3 Qz14f7 Qz60f Qz7e Qz32a3 Qz1a3 Qz5 Qz1d Qz112e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_entry_cache input ctxt s0 k b sys lower bs arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->entry_cache start b bs arr.
Proof.
intros D start U P At Site Time B.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D (reached_trans _ _ _ _ _ _ At Site) Time U P)
as(b0 & hp & world & base & bo & item & At0 & _ & H & _ & Name & Early & Work & Cache & _ & _ & Place & _).
pose proof(unique_beacon_call_state start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as <-.
rewrite B in Name;injection Name as <-.
exists hp,world,item;refine(conj H(conj Work(conj Cache(conj Place _)))).
intros c len Seg;left;exact(Early c len Seg).
Qed.

Lemma cache_catalog_identity {F}(s:state 64 F) bo arr pl rows n bs c bo0 arr0 pl0 rows0 n0 bs0 c0:
prior_withdrawal_catalog s bo arr pl rows n bs c ->prior_withdrawal_catalog s bo0 arr0 pl0 rows0 n0 bs0 c0 ->
bs=bs0 /\arr=arr0.
Proof.
intros ((B & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (O & _ & _ & Fields) & _) & _)
((B0 & _) & (idx0 & h0 & key0 & log0 & hdr0 & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (O0 & _ & _ & Fields0) & _) & _).
rewrite B in B0;injection B0 as <-;rewrite O in O0;injection O0 as <-.
destruct(Fields 56 arr (or_introl eq_refl))as(_ & _ & A).
destruct(Fields0 56 arr0 (or_introl eq_refl))as(_ & _ & A0).
rewrite A in A0;injection A0 as <-;auto.
Qed.
End Qz356e.

Module Qz356f.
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
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz1cba Qz20dc Qz1c7 Qzdb Qz2f5 Qz14f7 Qz184f Qz173d Qz3a6 Qz2f4 Qz436 Qz17 Qz19a3 Qz60f Qz19d Qz7e Qz50 Qz32a3 Qz17fb Qz5 Qz9fd Qz1d Qz9ae Qz162 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem decoder_entry_cache (start s t:state 64 HostMemory.HostMemory) lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs c ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M B U P Cut At Run C (hp & world & item & Ptr & Work & Cache & Place & Gap).
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Work as(Low & _).
pose proof(cache_regions_fit s h world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t h top world item Cache Grow _ Dom Byte _).
+ exact(run_keeps_key (strlit "ws")outside_state_init (proj1 decoder_keeps_ws)(tx_decoder_body,s)(path_code _ _ (proj1 M) _ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
+ intros b len a Reg [L R];specialize(Fit b len Reg);apply Older;lia.
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Older;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(proj2(older_block_rows s t bs pl rows n bo arr c h _ C H Dom Byte Older Sep)).
Qed.

Definition guarded_cache (start first:state 64 HostMemory.HostMemory) bo arr pl rows n bs ws s :=
guarded_transaction_state first bo arr pl rows n bs ws s /\entry_cache start s bs arr.

Lemma guarded_cache_entry (start first:state 64 HostMemory.HostMemory) lower bo arr pl rows n bs ws en:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->
guarded_cache start first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_cache start first bo arr pl rows n bs ws u ->
guarded_cache start first bo arr pl rows n bs ws v) ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->guarded_cache start first bo arr pl rows n bs ws en.
Proof.
intros M B U P Seed Body At Cut.
set(I:=guarded_cache start first bo arr pl rows n bs ws).
assert(Frame:forall u v,state_frame v=state_frame u ->I u ->I v).
{ intros u v E (G & Cache);split.
- exact(guarded_transaction_frame first bo arr pl rows n bs ws u v E G).
- change(entry_cache start (state_frame v) bs arr);rewrite E;exact Cache. }
refine(reached_transaction_entry_invariant start lower I Frame _ Body en M At Cut Seed).
intros u v rv Site Run T ((Mu & [Out Cat] & Word & Rows) & Cache).
split;[|exact(decoder_entry_cache start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Cache)].
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Rows)as(E & End).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(lia) Site Run Out).
- intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
Qed.
End Qz356f.

Module Qz3570.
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
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzcdb Qz1c7 Qz17dc Qz3 Qz14f7 Qz437 Qz19a8 Qz22 Qz31c Qz17 Qz19a3 Qz60f Qz7e Qz356e Qz356f Qz32a3 Qz5 Qz1d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cache_changes (start b:state 64 HostMemory.HostMemory) lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->lower<=clock init ->
guard init ->entry_cache start b bs arr ->entry_cache start init bs arr) /\
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->entry_cache start u bs arr ->entry_cache start v bs arr).
End Qz3570.

Module Qz3571.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz356d Qzce4 Qzcdb Qzce6 Qzce5 Qz17 Qz19a3 Qz60f Qz7e Qz50 Qz10dc Qz3570 Qz32a3 Qz3382 Qz1d Qz1a2.
Open Scope N_scope.

Import finite_map.

Import string.
Import mlstring.
Local Opaque evaluate guestAst.

Definition cache_system_returns (b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall z,evaluate(beacon_call,b)=(None,z) ->lower<=clock z ->guard z) /\
(forall h v,reached first_system_site b history_call_site h ->
(exists z,evaluate(beacon_call,b)=(None,z) /\clock h<=clock z /\state_frame h=state_frame z) ->
evaluate(history_call,h)=(None,v) ->lower<=clock v ->guard h /\guard v).

Definition cache_calls (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let Q:=fun s=>entry_cache start s bs arr in
(forall z,evaluate(beacon_call,b)=(None,z) ->lower<=clock z ->guard b ->guard z ->Q b ->Q z) /\
(forall h v,reached first_system_site b history_call_site h ->
(exists z,evaluate(beacon_call,b)=(None,z) /\clock h<=clock z /\state_frame h=state_frame z) ->
evaluate(history_call,h)=(None,v) ->lower<=clock v ->guard h ->guard v ->Q h ->Q v) /\
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->Q u ->Q v).

Theorem cache_changes_from_calls (start b:state 64 HostMemory.HostMemory) lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start beacon_call_site b ->
w2n bs<=w2n arr ->guarded_transaction_state b bo arr pl rows n bs ws b ->
cache_system_returns b lower bo arr pl rows n bs ws ->
cache_calls start b lower bo arr pl rows n bs ws ->cache_changes start b lower bo arr pl rows n bs ws.
Proof.
intros M B U P R Before Gb (Beacon & Hist) (BeaconStep & HistoryStep & Tx).
split;[|exact Tx].
intros initial Site Time _ First.
refine(proj2(proj2(catalog_prefix_actual start b initial lower bo arr pl rows n bs ws
(fun s=>entry_cache start s bs arr) M B U P _ _ _ R
(conj(proj1 Gb)(conj(proj2(proj1(proj2 Gb))ws eq_refl)First)) _ _ Site Time))).
- intros u v E C;change(entry_cache start(state_frame v)bs arr);rewrite E;exact C.
- intros u v Visit T Run C;exact(fresh_entry_cache start u v lower bo arr pl rows n bs ws M B U P T Visit Run C Before).
- intros u v Mu Run C;exact(ancestor_entry_cache start u v bo arr pl rows n bs ws Mu Run C Before).
- intros z Run T (_ & _ & Cache);pose proof(Beacon z Run T)as G.
exact(conj(proj1 G)(conj(proj2(proj1(proj2 G))ws eq_refl)(BeaconStep z Run T Gb G Cache))).
- intros h v Rh Prior Run T (_ & _ & Cache).
destruct(Hist h v Rh Prior Run T)as(Gh & Gv).
exact(conj(proj1 Gv)(conj(proj2(proj1(proj2 Gv))ws eq_refl)(HistoryStep h v Rh Prior Run T Gh Gv Cache))).
Qed.
End Qz3571.

Module Qz3572.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1cba Qz20dc Qz6b5 Qz6b3 Qzdb Qz3 Qz2f5 Qz1 Qz184f Qz2f4 Qz436 Qz46 Qz1ad Qz26f0 Qz2aa8 Qz7 Qz11fa Qz17 Qzc30 Qz60f Qz19d Qz7e Qz9ff Qz50 Qz32a3 Qz1553 Qz1a3 Qzdea Qzf0b Qz67b Qz1554 Qz9fd Qz1d Qz9ae Qz29e4 Qz5f4 Qz5f5 Qz162 Qz9f7 Qzd66 Qz1444 Qzc31.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz3279 Qz2b73 Qzc2d Qz2ff Qz14e7 Qz13e7.
Local Opaque evaluate guestAst.


Import Qz26a7 Qz1a20 Qz2b6f Qz9f7 Qz67b Qz9fd Qz13e7.

Import Qz2b70.
Theorem mark_account_origin (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
builder_index_origin s t.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold heap_ptr_at in PH;rewrite H in PH;injection PH as <-.
refine(account_index_origin_step s t hp top index H Top (proj1 Span) Ix Name Dom Byte
(Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) _).
intros b len a P0 Cell.
pose proof(proj2(instance_span s hp index b len Ix P0))as End.
specialize(IndexGap b len P0);unfold contained_word in Cell;unfold segment_apart in IndexGap.
apply Write;[lia|];intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3572.

Module Qz3573.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1cba Qz20dc Qz6b5 Qz6b3 Qzdb Qz3 Qz2f5 Qz1 Qz184f Qz2f4 Qz436 Qz46 Qz1ad Qz26f0 Qz2aa8 Qz7 Qz11fa Qz17 Qzc30 Qz60f Qz19d Qz7e Qz9ff Qz50 Qz32a3 Qz1553 Qz1a3 Qzdea Qzf0b Qz67b Qz1554 Qz9fd Qz1d Qz9ae Qz29e4 Qz5f4 Qz5f5 Qz162 Qz9f7 Qzd66 Qz1444 Qzc31.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz3279 Qz2b73 Qzc2d Qz2ff Qz14e7 Qz13e7.
Local Opaque evaluate guestAst.

Theorem prior_mark_reads (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
forall bound,history_reads_within s dir (heap_reads bound) ->
history_reads_within t dir (heap_reads bound).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own bound Reads.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold heap_ptr_at in PH;rewrite H in PH;injection PH as <-.
refine(prior_reads_step s t dir bound hp top parts records zones index Reads Dir Name Ix
(path_mapped _ _ _ _ M Site) Top (proj1 Span) Dom Byte
(Names _ (or_intror(or_intror(or_introl eq_refl)))) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) _).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp /\segment_apart b len packet (w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(directory_piece_bounds _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(instance_span s hp index b len Ix P0))(IndexGap b len P0)). }
unfold contained_word in Cell;unfold segment_apart in Space;apply Write;[lia|].
intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3573.

Module Qz3574.
Import Qz3572.
Import Qz2b91.
Import Qz3573.
Import Qz34ab.
Import Qz2b93.
Import Qz2b90 Qz2b8c.
Import Qz2b97 Qz32a8 Qz21b1 Qzefa Qz1444.
Import Qz2b8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1cba Qz20dc Qz6b5 Qz6b3 Qzdb Qz3 Qz2f5 Qz1 Qz184f Qz2f4 Qz436 Qz46 Qz1ad Qz26f0 Qz2aa8 Qz7 Qz11fa Qz17 Qzc30 Qz60f Qz19d Qz7e Qz9ff Qz50 Qz32a3 Qz1553 Qz1a3 Qzdea Qzf0b Qz67b Qz1554 Qz9fd Qz1d Qz9ae Qz29e4 Qz5f4 Qz5f5 Qz162 Qz9f7 Qzd66 Qz1444 Qzc31.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz32e4 Qz32a7 Qz32a6 Qzc2d Qz2ff Qz14e7 Qz13e7.
Local Opaque evaluate guestAst.

Theorem mark_read_layout (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
entry_cache start s bs arr ->
(forall hp world item,heap_ptr_at s hp ->witness_storage_cache s hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w) ->
builder_cache_layout s dir ->storage_cache_header s bs ->packet_cache_registry s bs arr packet ->history_handoff t bs arr /\builder_cache_layout t dir /\
((forall tab,FLOOKUP(globals t)(builder_index_name true)=Some(ValWord tab) ->
w2n tab+88<=w2n packet) ->storage_cache_header t bs /\forall key,pending_archive s bs arr packet key ->current_archive t bs arr key) /\
(forall key,(forall w q,live_cache s w q ->cache_buffer_order bs key q) ->
forall h w q,heap_ptr_at t h ->witness_storage_cache t h w q ->cache_buffer_order bs key q).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own (h & world & item & Ptr & Work & Cache & Place & Gap) Apart Seed Header Registry.
pose proof(mark_account_origin start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own)as MarkIx.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite frame_slot_offset in Small by(pose proof(w2n_lt hp);lia);lia]. }

assert(Initial:sourceBase<=w2n world).
{ refine(N.le_trans _ _ _ _ Low);vm_compute;discriminate. }
assert(After:witness_storage_cache t top world item).
{ refine(cache_regions_frame s t hp top world item Cache (proj1 Span) _ Dom Byte _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(system_mark_dec,s)
(path_code _ _ (proj1 M) _ _ Site)mark_world_keep _ t Done).
- intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold contained_word in Cell;lia|].
apply Write;[unfold contained_word in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)]. }
pose proof Catalog as FullCatalog.
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold heap_ptr_at in PH;rewrite H in PH;injection PH as <-.
assert(LiveS:live_cache s world item).
{ exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))). }
split.
{ refine(mark_history_handoff start s t lower packet hp rv bs arr world item M Base U P Site Out H Valid Done Cut ltac:(lia) LiveS _ _ Registry).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros other bound Reads.
pose proof Reads as(_ & _ & _ & _ & (_ & Tab & _) & _).
rewrite(proj1(proj2 Dir))in Tab;injection Tab as <-.
exact(prior_mark_reads start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables FullCatalog Msg Ext Own bound Reads). }
split;[|split].
3:{ intros key Safe h w q _ (World & (_ & SlotQ) & _ & _ & Rq).
destruct After as(Wt & (_ & St) & _ & _ & R).
rewrite Wt in World;injection World as <-.
assert(q=item).
{ refine(reusable_address_unique t h top q item (fresh_instance_is_reusable _ _ _ Rq)
(fresh_instance_is_reusable _ _ _ R) _);rewrite St in SlotQ;now injection SlotQ. }
subst q;exact(Safe world item LiveS). }
2:{ intros EarlyIndex.
assert(New:live_cache t world item).
{ exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
split.
2:{ intros key Pending w q Q.
destruct(live_cache_unique t world item w q New Q)as(-> & ->).
refine(Pending t hp H (mark_storage_identity start s t lower packet hp rv M Base U P Site Out H Valid Done Cut ltac:(lia) EarlyIndex)
MarkIx (Names _ (or_intror(or_intror(or_introl eq_refl)))) _ Dom Byte Write world item LiveS).
intros p Hp;unfold heap_ptr_at in Hp,Top;rewrite Top in Hp;injection Hp as <-;exact(proj1 Span). }
refine(mark_storage_header start s t lower packet hp rv bs world item M Base U P Site Out H Valid Done Cut ltac:(lia) Header LiveS _ EarlyIndex).
exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
refine(builder_cache_layout_step s t dir hp top parts records zones index world item Seed _ _ Dir Name Ix
(path_mapped _ _ _ _ M Site) Top (proj1 Span) Dom Byte
(Names _ (or_intror(or_intror(or_introl eq_refl)))) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) _).
- exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp /\segment_apart b len packet (w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(directory_piece_bounds _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(instance_span s hp index b len Ix P0))(IndexGap b len P0)). }
unfold contained_word in Cell;unfold segment_apart in Space;apply Write;[lia|].
intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3574.

Module Qz3575.
Import Qz2b91.
Import Qz34ab.
Import Qz2b93.
Import Qz2b8c Qz156d.
Import Qz2b97 Qz13e5 Qz1cba Qzc31.
Import Qz2b8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1cba Qz20dc Qz6b5 Qz6b3 Qzdb Qz3 Qz2f5 Qz1 Qz184f Qz2f4 Qz436 Qz46 Qz1ad Qz26f0 Qz2aa8 Qz7 Qz11fa Qz17 Qzc30 Qz60f Qz19d Qz7e Qz9ff Qz50 Qz32a3 Qz1553 Qz1a3 Qzdea Qzf0b Qz67b Qz1554 Qz9fd Qz1d Qz9ae Qz29e4 Qz5f4 Qz5f5 Qz162 Qz9f7 Qzd66 Qz1444 Qzc31.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz32e4 Qz3574 Qz32a6 Qz3260 Qz14e3 Qz14be Qz13e7 Qz14e7.
Local Opaque evaluate guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition marked_layout (start sys:S) bs arr :=
exists before mark packet dir,reached body sys system_incorporate_then_mark before /\
has_word before(strlit "out")packet /\evaluate(system_incorporate_call,before)=(None,mark) /\
entry_cache start mark bs arr /\builder_cache_layout mark dir /\storage_cache_header mark bs /\packet_cache_registry mark bs arr packet /\
(forall buf,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
pending_archive mark bs arr packet buf /\forall w q,live_cache mark w q ->cache_buffer_order bs buf q) /\
forall hp world item,heap_ptr_at mark hp ->witness_storage_cache mark hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w.

Theorem joined_read_layout (start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->joined_incorporation sys fin rv bs pl rows n bo arr cell ->
marked_layout start sys bs arr ->entry_cache start fin bs arr /\history_handoff fin bs arr /\exists dir,builder_cache_layout fin dir /\
((forall buf tab,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
FLOOKUP(globals fin)(builder_index_name true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->
archived_header sys fin bs arr) /\
(forall buf,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
forall hp w q,heap_ptr_at fin hp ->witness_storage_cache fin hp w q ->cache_buffer_order bs buf q).
Proof.
intros M Base U P Root Run Cut Sponge Merge (u & v & out & dir & Ru & Out & Ev & Cache & Layout & Header & Registry & Order & Apart).
destruct Merge as(before & mark & last & packet & tx & log & buf & directory & floor & msg & fence & tab & stop &
At & Packet & Inc & Mark & RetFrame & Geo & J & Early & Room & Ext & Rows & Output & Keep & Gr & Safe).
assert(u=before)by exact(incorporate_site_unique sys u before(path_code _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as <-.
unfold has_word in Out;rewrite Packet in Out;injection Out as <-.
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:has_word mark(strlit "out")packet)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Inc);exact Packet).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Ident:dir=directory).
{ destruct Layout as((_ & _ & _ & _ & _ & (_ & A & _) & _) & _).
destruct Safe as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & B & _) & _).
rewrite A in B;now injection B. }
subst dir.
split.
- change(entry_cache start(state_frame fin)bs arr);rewrite RetFrame.
exact(mark_entry_cache start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P (reached_trans _ _ _ _ _ _ Root Visit) OutM Mark ltac:(lia) Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl)) Cache Apart).
- destruct(mark_read_layout start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P (reached_trans _ _ _ _ _ _ Root Visit) OutM Mark ltac:(lia) Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl)) Cache Apart Layout Header Registry)as(Saved & End & Storage & Key).
split;[exact(history_handoff_same last fin bs arr RetFrame Saved)|].
exists directory.
split;[exact(builder_layout_same last fin directory RetFrame End)|split].
{ intros Bound;apply(archived_header_frame last fin sys sys bs arr RetFrame eq_refl).
assert(Low:forall ix,FLOOKUP(globals last)(builder_index_name true)=Some(ValWord ix) ->
w2n ix+88<=w2n packet).
{
intros ix Name;destruct Geo as[BufKey _ _ _ _ BufEnd _].
specialize(Bound buf ix BufKey).
rewrite(f_equal (@globals 64 HostMemory.HostMemory)RetFrame:globals fin=globals last)in Bound.
specialize(Bound Name).
destruct Gr as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _);lia. }
destruct(Storage Low)as(Stored & Archive);split;[exact Stored|].
intros key Name;exact(Archive key(proj1(Order key Name))). }
intros key Name hp w q.
change(heap_ptr_at(state_frame fin)hp ->witness_storage_cache(state_frame fin)hp w q ->cache_buffer_order bs key q).
rewrite RetFrame;exact(Key key (proj2(Order key Name)) hp w q).
Qed.
End Qz3575.

Module Qz3576.
Import Qz2b91.
Import Qz34ab.
Import Qz2b93.
Import Qz2b8c.
Import Qz2b97 Qz13e5 Qzc31 Qz162.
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
Import Qzce4 Qzcdb Qz3 Qzce6 Qz436 Qzce5 Qz2aa8 Qz17 Qz19a3 Qz60f Qz19d Qz7e Qz50 Qz10dc Qz32a3 Qz32e4 Qz3571 Qz1a3 Qz5 Qz1d Qz1f54 Qz2dd9 Qz2ddd Qz19a9 Qz1a2.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition history_cache_origin (b u:state 64 HostMemory.HostMemory) args :=
(reached first_system_site b history_call_site u /\
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args /\
exists z,evaluate(beacon_call,b)=(None,z) /\clock u<=clock z /\state_frame u=state_frame z).

Definition system_cache_origin (b u:state 64 HostMemory.HostMemory) args :=
(u=b /\args=beacon_args) \/history_cache_origin b u args.

Definition cache_body_steps_for (origin:state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->list (exp 64) ->Prop) (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall u args ls rv fin,let sys:=set_locals ls(dec_clock u) in
origin b u args ->system_call_entry args u sys ->reached Qz1d.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
guard sys ->guard fin ->joined_incorporation sys fin rv bs pl rows n bo arr ws ->
entry_cache start sys bs arr ->incorporated_cache start sys bs arr) /\
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->entry_cache start u bs arr ->entry_cache start v bs arr).

Definition cache_body_steps :=cache_body_steps_for system_cache_origin.
Import Qz2b8a.
Import Qz34e2.
Definition later_cache_steps (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
cache_body_steps_for (fun b u args=>history_cache_origin b u args /\history_entry_reservations u bs arr)
start b lower bo arr pl rows n bs ws.

Import Qz2c6a Qz2f5 Qz2631 Qz9ae Qz5f4 Qz5f5.

Import Qz3575 Qz12f9.
Lemma first_layout_from_mark (start sys:state 64 HostMemory.HostMemory) bs arr:
code sys=guest_table ->beacon_mark_cache start sys bs arr ->
entry_cache start sys bs arr ->marked_layout start sys bs arr.
Proof.
intros M (before & mark & packet & At & Packet & Inc & Cache)
(_ & world & item & _ & Work & (Name & _) & _).
assert(Workspace:forall ws,FLOOKUP(globals mark)(strlit "ws")=Some(ValWord ws) ->witness_cache_after_workspaces start ws).
{
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
intros ws W;rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ M system_keeps_cache_pointer Visit)),Name in W.
injection W as <-;exact Work. }
destruct(Cache Workspace)as((CacheAt & Gap) & dir & Layout & Header & Registry & Order).
exists before,mark,packet,dir;exact(conj At(conj Packet(conj Inc(conj CacheAt(conj Layout(conj Header(conj Registry(conj Order Gap)))))))).
Qed.

Lemma first_cache_from_mark (start sys:state 64 HostMemory.HostMemory) bs arr:
code sys=guest_table ->beacon_mark_cache start sys bs arr ->
entry_cache start sys bs arr ->incorporated_cache start sys bs arr.
Proof.
intros M Mark Cache.
destruct(first_layout_from_mark start sys bs arr M Mark Cache)as(before & mark & packet & dir & At & Packet & Inc & Cached & _ & _ & _ & _ & Gap).
exists before,mark,packet;exact(conj At(conj Packet(conj Inc(conj Cached Gap)))).
Qed.

(* The second system call observes the same memory and globals as the
   beacon return. Its local variables and clock may already have changed. *)
Lemma history_entry_layout (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->w2n sponge_frontier<=w2n bs ->
entry_cache start b bs arr ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
system_call_entry beacon_args b sys ->reached Qz1d.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
beacon_mark_cache start sys bs arr /\joined_incorporation sys z rv bs pl rows n bo arr ws) ->
forall u args,history_cache_origin b u args ->lower<=clock u ->history_entry_reservations u bs arr.
Proof.
intros M B U P Site Sponge Cache First u args (_ & _ & z & Run & Time & Frame) Cut.
destruct beacon_call_shape as(Sb & Ab).
assert(At:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
destruct(open_system_call2 b z beacon_args (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Site At)) Run)
as(ls & rv & fin & Done & -> & Reach & Ent).
set(sys:=set_locals ls(dec_clock b))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Reach))as Root.
assert(T:lower<=clock fin)by exact(N.le_trans _ _ _ Cut Time).
destruct(First ls rv fin Ent Root Done T)as(Mark & Join).
destruct(joined_read_layout start sys fin rv lower bs pl rows n bo arr ws M B U P Root Done T Sponge Join
(first_layout_from_mark start sys bs arr (path_code _ _ (proj1 M) _ _ Root) Mark Cache))
as(_ & Saved & dir & Layout & Header & Order).
split;[exact(history_handoff_same fin u bs arr Frame Saved)|].
assert(Key:FLOOKUP(globals fin)builder_key=FLOOKUP(globals sys)builder_key).
{ exact(run_keeps_key _ _ (proj1 builder_key_checks)(body,sys)
(path_code _ _(proj1 M)_ _ Root) ltac:(vm_compute;reflexivity) _ _ Done). }
exists dir;split;[exact(builder_layout_same fin u dir Frame Layout)|split].
{ intros Bound;refine(archived_header_frame fin u sys u bs arr Frame _ _).
- rewrite(f_equal (@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Key.
- apply Header.
intros buf tab K I;apply(Bound buf tab);
rewrite(f_equal (@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);[now rewrite Key|exact I]. }
intros key Name hp w q.
change(heap_ptr_at(state_frame u)hp ->witness_storage_cache(state_frame u)hp w q ->cache_buffer_order bs key q).
rewrite Frame.
refine(Order key _ hp w q).
rewrite <-Key,<- (f_equal (@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Name.
Qed.

Lemma cache_steps_after_beacon (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
code start=guest_table ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
system_call_entry beacon_args b sys ->reached Qz1d.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
beacon_mark_cache start sys bs arr) ->
(forall u args,history_cache_origin b u args ->lower<=clock u ->history_entry_reservations u bs arr) ->
later_cache_steps start b lower bo arr pl rows n bs ws ->
cache_body_steps start b lower bo arr pl rows n bs ws.
Proof.
intros M First Layout (Later & Tx);split;[|exact Tx].
intros u args ls rv fin sys Origin Entry Root Run Time G G' Joined.
destruct Origin as[(-> & ->)|History].
- exact(first_cache_from_mark start sys bs arr (path_code _ _ M _ _ Root)(First ls rv fin Entry Root Run Time)).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock fin<=clock u-1)in Ct.
exact(Later u args ls rv fin (conj History(Layout u args History ltac:(lia))) Entry Root Run Time G G' Joined).
Qed.

Theorem system_call_cache (start b u v:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x args:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->w2n sponge_frontier<=w2n bs ->
cache_body_steps start b lower bo arr pl rows n bs ws ->
system_cache_origin b u args ->
reached Qz1d.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
lower<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->
guarded_transaction_state b bo arr pl rows n bs ws v ->
block_environment_rows u bs bo ->memory u x=memory b x ->
call_writers5 start lower bo arr pl rows n bs ws x b u args ->
entry_cache start u bs arr ->entry_cache start v bs arr.
Proof.
intros M Base U P Sponge (Steps & _) Origin Site Run T Gu Gv Eu W Writers Cache.
destruct(open_system_call2 u v args (path_code _ _ (proj1 M) _ _ Site) Run)as(ls & rv & fin & Done & -> & Reach & Ent).
set(sys:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
pose proof(guarded_transaction_frame b bo arr pl rows n bs ws u sys eq_refl Gu)as Gs.
pose proof(guarded_transaction_frame b bo arr pl rows n bs ws (set_locals(locals u)fin) fin eq_refl Gv)as Gf.
destruct(Writers ls rv fin Ent Root Gs Eu W Done T)as(_ & Join & _).
change(entry_cache start(state_frame u)bs arr)in Cache.
pose proof(Steps u args ls rv fin Origin Ent Root Done T Gs Gf Join Cache)as Inc.
change(entry_cache start(state_frame fin)bs arr).
exact(joined_entry_cache start sys fin rv lower bs pl rows n bo arr ws M Base U P Root Done T Sponge Join Inc).
Qed.

Theorem cache_calls_from_bodies (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x hargs:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->w2n sponge_frontier<=w2n bs ->
reached Qz1d.entry_call start beacon_call_site b ->
block_environment_rows b bs bo ->
call_writers5 start lower bo arr pl rows n bs ws x b b beacon_args ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
(forall h,reached first_system_site b history_call_site h ->call_writers5 start lower bo arr pl rows n bs ws x b h hargs) ->
(forall z,evaluate(beacon_call,b)=(None,z) ->lower<=clock z ->block_environment_rows z bs bo /\memory z x=memory b x) ->
cache_body_steps start b lower bo arr pl rows n bs ws ->cache_calls start b lower bo arr pl rows n bs ws.
Proof.
intros M Base U P Sponge R Eb Beacon Ah Hist Return Steps.
split;[|split;[|exact(proj2 Steps)]].
- intros z Run T Gb Gz.
destruct beacon_call_shape as(Sb & Ab).
assert(At:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
exact(system_call_cache start b b z lower bo arr pl rows n bs ws x beacon_args M Base U P Sponge Steps
(or_introl(conj eq_refl eq_refl))(reached_trans _ _ _ _ _ _ R At) Run T Gb Gz Eb eq_refl Beacon).
- intros h v Rh Prior Run Tv Gh Gv.
pose proof Prior as(z & Bz & Tz & Eq).
pose proof(evaluate_clock _ _ _ _ Run).
destruct(Return z Bz ltac:(lia))as(Ez & Wz).
assert(Eh:block_environment_rows h bs bo)by(change(block_environment_rows(state_frame h)bs bo);rewrite Eq;exact Ez).
assert(Wh:memory h x=memory b x)by(change(memory(state_frame h)x=memory b x);rewrite Eq;exact Wz).
assert(At:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
rewrite Ah in At,Run.
exact(system_call_cache start b h v lower bo arr pl rows n bs ws x hargs M Base U P Sponge Steps
(or_intror(conj Rh(conj Ah Prior)))(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ R Rh) At)
Run Tv Gh Gv Eh Wh (Hist h Rh)).
Qed.
End Qz3576.

Module Qz3577.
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
Import Qz352e Qz2dd1 Qz352f Qzfd7 Qz29d Qzd59 Qz17dc Qz154e Qz3 Qz2f5 Qz1 Qz437 Qz751 Qz436 Qz2d09 Qz46b Qz22 Qz31c Qz99a Qzd57 Qz99b Qz191 Qz17 Qz9e3 Qz1736 Qz2cff Qz2d0a Qz1870 Qz1819 Qz2ce9 Qz187d Qz1873 Qz147d Qz1562 Qz60f Qz2d10 Qz1565 Qz19d Qz996 Qz7e Qz353f Qz3540 Qz1a3 Qz5 Qz67b Qz21f6 Qz220b Qz1d Qz9ec Qz1a2 Qz189c.
Import Qz3297.
Open Scope N_scope.

Import Qz354f Qz356a Qz3294 Qz3295 Qz3297 Qz18f8.

Definition invocation_fee_links (site:state 64 HostMemory.HostMemory):=
forall bs tx log,FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log site.

Theorem indexed_fee_links input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_links start lower ->(exists e,indexed_admission start site e lower) ->
caller_table_links site ->invocation_fee_links site.
Proof.
intros D start U P Index (e & Via & pre & mid & first & b & pl & rs & n & bo & arr & ws & cells & Path)
SiteLinks bs tx log Bs Ts J Low Before.
split;[exact SiteLinks|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(indexed_environment_owner input ctxt s0 k pre mid e first lower b pl rs n bo arr ws cells D U P Path
(Index pre mid e first b pl rs n bo arr ws cells Path))as Owner.
refine(admission_journal_ready start site e lower tx log M Via Low Before _).
destruct Via as(_pre & _mid & _ & _ & _ & _ & _ & Heap & Frame & Older).
destruct(admission_fields_from_site e site bs tx Frame Heap Older ltac:(lia) Bs Ts SiteLinks)as(Fields & Bound).
refine(conj Fields(conj Bound(Owner tx log _ _))).
- destruct Frame as(_ & _ & _ & _ & WarmKeys).
rewrite <-(WarmKeys (strlit "ts") (or_introl eq_refl));exact Ts.
- destruct Frame as(_ & _ & _ & _ & WarmKeys).
rewrite <-(WarmKeys (strlit "journal") (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact J.
Qed.
End Qz3577.

Module Qz3578.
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
Import Qz1 Qz355d Qz355e Qz15ba Qzd77 Qzd6c Qz5 Qz256b Qz179f Qz162.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import alignment.

Theorem attach_sender_region {F}(s:state 64 F)bs tx msg fence first fence' first' left key:
message_tables_owning s bs tx msg fence first left ->
reserved_address_key s bs tx msg fence' first' key ->
message_tables_owning s bs tx msg fence first(fun b len=>left b len \/(b=key /\len=24)).
Proof.
intros(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & Active & Unique & Bounds)
(_ & right & (h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds') & Own).
pose proof(seed_runtime_group s h _ _ Active)as Group.
unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len [I|[-> ->]];[exact(Bounds b len I)|exact(Bounds' key 24 Own)]]].
split;[|exact(proj2 Active)];intros item I;split;[exact(proj1(proj1 Active item I))|].
intros b len d size [L|[-> ->]] Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)key 24 d size Own Seg)].
Qed.
End Qz3578.

Module Qz3579.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd6b Qzd62 Qzd57 Qz1793 Qz51 Qz1822 Qzf0b Qz5 Qz9ec Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition with_sender (base:word 64->N->Prop)(key b:word 64) n:=
base b n \/ (b=key /\n=24).
End Qz3579.

Module Qz357a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd6b Qzd62 Qzdb Qz1 Qz18f8 Qzd68 Qz1853 Qz2d66 Qz22 Qz17 Qz4b8 Qz1fe9 Qzdc9 Qz2d68 Qz3a5 Qz1740 Qz1e1f Qz2dca Qz2dc9 Qz2ff Qz60f Qz7e Qz355d Qz355f Qz3578 Qz355e Qz2dd2 Qz1822 Qz18be Qzd77 Qz19b Qz5 Qz1d Qz9ec Qz162 Qz173e Qz1852 Qz18ad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz3579 Qz18bb Qz2f5 Qz99a Qzfd7 Qzd59 Qz19ac Qzf0b.

Import alignment.
Definition payment_children_for {F}(start:state 64 F) (lower:N)(bo arr pl rows n bs ws:word 64)
(sc:state 64 F) (sc_ls:fmap mlstring (panSem.v 64)) (result:state 64 F) (value:panSem.v 64)
(obligation:state 64 F->word 64->word 64->word 64->word 64->word 64->word 64->N->word 64->word 64->(word 64->N->Prop)->(word 64->Prop)->Prop):=
let site:=sc in let ls:=sc_ls in let ret:=result in let val:=value in
forall key msg ptr tx log buf dir floor fence first,
let entry:=set_locals ls(dec_clock site)in
let owns:=with_sender (with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(block_key_address bs)arr) key in
has_word site(strlit "sender")key ->gas_cell site msg 16=Word key ->aligned 3 key ->
reached Qz1d.entry_call start invoke_message site ->
Qz7e.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->
wrapper_entry_layout bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->
creation_journal_names site log /\creation_journal_bounds bs tx log bo arr floor ->
message_tables_owning entry bs tx msg fence first owns ->cold_message_rows site bs tx fence ->storage_before site tx fence ->beneficiary_position site bs bo ->
wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence ->
warmed_message_tables site msg fence first ->Qz1fe9.message_sender_region site bs tx msg fence first ->(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg fence) ->
((ptr<>n2w 0 ->gas_cell site msg 32=Word ptr) /\(ptr=n2w 0 ->created_warm_key_range site msg msg)) ->
(ptr=n2w 0 \/sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs) ->
obligation entry ptr msg tx log buf dir floor fence first owns (beneficiary_watch site).

Import Qz33a6 Qz189c Qz18a0.
End Qz357a.

Module Qz357b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd6b Qzd62 Qzdb Qz1 Qz18f8 Qzd68 Qz1853 Qz2d66 Qz22 Qz17 Qz4b8 Qz1fe9 Qzdc9 Qz2d68 Qz3a5 Qz1740 Qz1e1f Qz2dca Qz2dc9 Qz2ff Qz60f Qz7e Qz355d Qz355f Qz3578 Qz355e Qz2dd2 Qz1822 Qz18be Qzd77 Qz19b Qz5 Qz1d Qz9ec Qz162 Qz173e Qz1852 Qz18ad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz3579 Qz18bb Qz2f5 Qz99a Qzfd7 Qzd59 Qz19ac Qzf0b.

Import alignment.

Import HostMemory.
Import Qz357a Qz32a3 Qz3560 Qz356a Qz329b Qz329d Qz436.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition wrapper_cache_cases (start:S) lower bo arr pl rows n bs ws site ls ret val:=
payment_children_for start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
creation_cache site bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start entry bs arr ->entry_cache start ret bs arr).
End Qz357b.

Module Qz357c.
Import Qz1a3.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz464 Qz51 Qz461 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz9d3 Qz3a5 Qz1a2.
Import Qzfd7 Qz7f Qza5 Qz2f5 Qz4b8 Qz630.
Import Qz194.
Import Qz64 Qzfea Qz183e Qz4b2.
Import Qz29ed Qz14b3 Qz5f6 Qz63b Qzfe1.
Import Qz4d1 Qz516 Qze6b Qz9b6 Qze68 Qz4da Qz4be Qz4bf Qz29d Qz99b Qz5da Qz2207.
Import Qz249 Qz995 Qzc2c Qz9ff Qz29ee Qz1876 Qz10b9 Qz684 Qz2a0 Qz321 Qz248.
Import Qz29e3 Qz5f5 Qz5f4 Qz50 Qz8c.
Theorem system_route_earlier_word {F}(start w t:state 64 F) lower bo cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->w2n cell+8<=w2n bo+88 ->
reached Qz1d.entry_call start system_route w ->FLOOKUP(globals w)(strlit "bo")=Some(ValWord bo) ->
evaluate(system_route,w)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall en z out,(forall msg,has_word w(strlit "m")msg ->has_word en(strlit "msg")msg) ->state_frame en=state_frame w ->reached system_route w message_wrapper en ->reached Qz1d.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z cell=memory en cell) ->
(forall en z out u v,reached system_route w system_incorporate_then_mark u ->reached Qz1d.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
reached Qz1d.entry_call start system_incorporate_then_mark u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
has_word u(strlit "out")out ->w2n cell+8<=w2n out ->evaluate(system_incorporate_call,u)=(None,v) ->lower<=clock v ->
memory v cell=memory u cell) ->
memory t cell=memory w cell.
Proof.
intros M B U P Small Root Name Run Time Wrapper Merge.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Self:reached system_route w system_out_bind w)by(apply reached_root).
change(evaluate(system_out_bind,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail)by reflexivity;rewrite Binding in Self,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)as(vs & body & ls & rt & val & z & last & Args & Look & En & Call & Post & Tail & Frame & Clock).
destruct route_callers as(_ & _ & _ & _ & Fn & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock w))in *.
destruct(message_buffer_allocated en z val C Call)as(out & -> & Heap & _).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in *.
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Suffix).
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Local:reached system_route w system_incorporate_then_mark u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Here:reached Qz1d.entry_call start system_incorporate_then_mark u)by(exact(reached_trans _ _ _ _ _ _ Root Local)).
rewrite system_incorporate_shape in Suffix.
destruct(returning_sequence system_incorporate_call _ _ _ _ eq_refl Suffix)as(v & Inc & Mark).
assert(AtMark:reached Qz1d.entry_call start system_mark_dec v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct(block_record_before_message start en lower M B U P (reached_trans _ _ _ _ _ _ Root En) ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia))as(b & h & Bo & Hp & Room).
change(FLOOKUP(globals w)(strlit "bo")=Some(ValWord b))in Bo;rewrite Name in Bo;injection Bo as <-.
rewrite Heap in Hp;injection Hp as <-.
assert(O:has_word u(strlit "out")out)by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:has_word v(strlit "out")out).
{ destruct(ordinary_call_exit _ _ _ _ _ Inc Logic.I)as(x & q & l & sh & value & end_ & _ & _ & _ & _ & ->);exact O. }
assert(Older:w2n cell+8<=w2n out).
{ lia. }
pose proof(system_mark_return_preserves_earlier start v last lower out _ rv M B U P AtMark Ov Older ltac:(lia) Mark)as Clean.
change(memory t cell=memory w cell).
rewrite(f_equal (fun s=>memory s cell) Frame : memory t cell=memory last cell),Clean.
rewrite(Merge en z out u v Local (reached_trans _ _ _ _ _ _ Root En) Call Here eq_refl eq_refl eq_refl O Older Inc ltac:(lia)).
assert(Arg:forall msg,has_word w(strlit "m")msg ->has_word en(strlit "msg")msg).
{ intros msg LocalMsg;cbn [extra.OPT_MMAP eval]in Args;rewrite LocalMsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _;reflexivity|discriminate Look]. }
exact(Wrapper en z out Arg eq_refl En (reached_trans _ _ _ _ _ _ Root En) Call Tz Name).
Qed.
End Qz357c.

Module Qz357d.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz46b Qz9e2 Qz46c Qz2a0.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qz99b Qzc97.
Local Opaque functions keeps_key Qz2f5.entry_ok after_fork_routine forallb.
Import Qzd05 Qz1113 Qzce4 Qzce6 Qz50 Qzce9.
Theorem installed_system_target_before_block input ctxt s0 k sys ptr key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord ptr) ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Member Target;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_target input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(path_code _ _ C _ _ Visit)as Cs;destruct(system_target_frames key Member)as(Stable & _ & Kept & _).
rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From));exact B|exact Fit].
Qed.
Definition previous_system_target_checked key:=
keeps_key key after_fork_routine(function_body guestFn_process_unchecked_system_transaction) &&
keeps_key key after_fork_routine after_beacon && keeps_key key after_fork_routine after_history.
Example previous_system_target_checks:forallb previous_system_target_checked system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
End Qz357d.

Module Qz357e.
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
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz2f5 Qz974.
Import Qz743 Qz5f2 Qz60f Qz31c Qzcf7 Qz9c4 Qzcf8 Qzcf9 Qzcfa Qzcfb Qz40a Qzcfc Qz9c3 Qz9d3 Qz9e3.
Import Qzcef Qzcfe Qzae8 Qz6b7.
Import Qzaff Qz9c6.
Import Qzcee.
Import Qz9ee Qzcdf.

Import Qzcff Qz9ed Qz436.
Theorem system_marks_earlier_word {F}(start sys mid mark after second done_:state 64 F)target cell lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz996.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at second hp ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock sys ->
112<=w2n owner ->88<=w2n cell ->w2n cell+8<=w2n owner ->memory done_ cell=memory sys cell.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached Qz1d.entry_call start Qz996.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_call_block_frame start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
pose proof(first_account_mark_block_frame start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0048.Qzae6.confined_first_rows start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(heap_ptr_at(state_frame second)hp)in H;rewrite Frame in H;change(heap_ptr_at after hp)in H;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto) ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
assert(F2:older_words second done_ base).
{ apply(live_account_mark_older_words second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H|change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_ & _ & _ & K0);destruct F1 as(_ & _ & _ & K1).
rewrite(F2 cell Above Below);change(memory(state_frame second)cell=memory sys cell);rewrite Frame;change(memory after cell=memory sys cell).
rewrite(K1 cell Above Below);change(memory(state_frame mark)cell=memory sys cell);rewrite E;exact(K0 cell Above Below).
Qed.
End Qz357e.

Module Qz357f.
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
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz1131.
Import Qz357e.
Theorem returning_system_lookup_earlier_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists st last rv target tx log builder,has_word sys(strlit "target")target /\memory st cell=memory sys cell /\reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init CellLo CellOld;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qzae6.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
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
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st cell=memory sys cell)by(exact(system_marks_earlier_word start sys mid mark after second st target cell lower tx h M (declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) ltac:(lia) ltac:(lia) ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High (conj Post (ex_intro _ result (conj Final Cont)))))))))).
Qed.
End Qz357f.
