From Candidate Require Import ProofBatch0065 ProofBatch0091 ProofBatch0101 ProofBatch0096 ProofBatch0089 ProofBatch0071 ProofBatch0006 ProofBatch0076 ProofBatch0013 ProofBatch0004 ProofBatch0044 ProofBatch0063 ProofBatch0001 ProofBatch0024 ProofBatch0057 ProofBatch0000 ProofBatch0075 ProofBatch0014 ProofBatch0035 ProofBatch0021 ProofBatch0119 ProofBatch0100 ProofBatch0038 ProofBatch0121 ProofBatch0059 ProofBatch0007 ProofBatch0090 ProofBatch0120 ProofBatch0003 ProofBatch0002 ProofBatch0095 ProofBatch0082 ProofBatch0036 ProofBatch0088 ProofBatch0064 ProofBatch0022 ProofBatch0043 ProofBatch0056 ProofBatch0034 ProofBatch0081 ProofBatch0011 ProofBatch0097 ProofBatch0062 ProofBatch0055 ProofBatch0084 ProofBatch0085 ProofBatch0023 ProofBatch0083 ProofBatch0053 ProofBatch0030 ProofBatch0039 ProofBatch0051 ProofBatch0104 ProofBatch0058 ProofBatch0010 ProofBatch0098 ProofBatch0111 ProofBatch0080 ProofBatch0094 ProofBatch0029 ProofBatch0031 ProofBatch0092 ProofBatch0099 ProofBatch0061 ProofBatch0093 ProofBatch0087 ProofBatch0069 ProofBatch0070 ProofBatch0066 ProofBatch0054 ProofBatch0060 ProofBatch0040 ProofBatch0108 ProofBatch0041 ProofBatch0077 ProofBatch0052 ProofBatch0015 ProofBatch0067 ProofBatch0078 ProofBatch0117 ProofBatch0016 ProofBatch0118 ProofBatch0037 ProofBatch0103 ProofBatch0102 ProofBatch0109 ProofBatch0110 ProofBatch0073 ProofBatch0012 ProofBatch0028 ProofBatch0048 ProofBatch0045 ProofBatch0027 ProofBatch0050 ProofBatch0025 ProofBatch0086 ProofBatch0049 ProofBatch0032 ProofBatch0072 ProofBatch0106.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz2f80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz207d Qz207e BBCopy Qz2517 Qz22eb Qz1f4d Qz1623 Qzd4 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz31b Qz1310 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz46f Qz2ac Qz2e7e Qz248f Qz5d5 Qz10 Qz81 Qzf19 Qz2f7a Qz2f7d Qz1061 Qze3 Qz5 Qz2f7e Qz1fc6 Qz1e Qzc Qz2f0a Qz2f0b Qz2e95 Qz2eb3 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Import Qz3 Qz1 Qz54 Qz223b Qz251e Qz477 Qz1bee Qz480 Qz2f2c Qz22eb Qz2f3b Qz2f67 Qz2c Qz1ef4 Qz1a9.
Import Qz229a Qz12ab Qz1ebf.
Import Qz2c8 Qz872 Qz31e Qzf0c Qz1345 Qze97 Qz24f3.
Definition paid_writer_duties {F}(a:state 64 F) (op:N) ev rec root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
funds_word h op ev rec root 32 site f args.
Definition paid_setup_duties {F}(a:state 64 F) (op:N) root:=
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre rr,evaluate(funds_setup op,h)=(rr,pre) ->launch_flow rr ->
gas_cell pre root 32=gas_cell a root 32).
Import Qz2ef7 Qz2ef6.
Import Qz2f7f.
Definition paid_success_duties {F}(a:state 64 F) (op:N) ev lower root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) -> lower<=clock pre ->
paid_prefix_anchor h pre ev root.

Definition paid_root_duties {F}(a:state 64 F) (op:N) ev lower root:=
paid_setup_duties a op root /\paid_success_duties a op ev lower root.

Lemma paid_recipient_setup input ctxt s0 k lower (a u:state 64 HostMemory.HostMemory) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
receipt_root a msg ->paid_writer_duties a op ev rec msg ->paid_setup_duties a op msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Root Writers h AtH En pre rr Exec Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mh.
exact(proj2(paid_setup_at msg 32 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Op Mh En Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec Flow
(or_intror(receipt_root_low a msg Root))
(fun site f args W Ne H=>or_intror(Writers h AtH En site f args W Ne H)))).
Qed.

Lemma payment_paid_word input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->selected_transfer_targets start lower ->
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
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->
forall base off,((base=ev /\off=112) \/
(off=32 /\receipt_root a base /\paid_root_duties a (w2n op) ev lower base)) ->
gas_cell u base off=gas_cell a base off.
Proof.
intros D start U P AWH (_ & _ & _ & _ & _ & _ & Lookup) GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena base off Mode.
pose proof(lookup_call_part _ _ (lookup_account_part _ _ _ Lookup))as B.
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
assert(TargA:readable_target bs tx msg fence first a ev)by exact(readable_target_frame bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame(dispatch_entry a(n2w(w2n op))) ->paid_ready h(opcode_decl(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells & Reg) & Tables & Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(readable_input_rows h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold active_child;rewrite(f_equal (@globals _ _) En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(runtime_readable_sender 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ (fun _=>Cells)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
destruct Mode as[(-> & ->)|(-> & Root & Pre & Success)].
- exact(paid_dispatch_pointer input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready).
- refine(paid_dispatch_at base 32 input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready (or_intror(receipt_root_low a base Root)) _ _).
intros h AtH En pre rr Exec Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as MhSite.
exact(conj(proj1(paid_setup_pointer input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Lop MhSite En Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Exec Flow))
(Pre h AtH En pre rr Exec Flow)).
intros h AtH En en mid Inner Ien Rows Call pre v tgt Prefix CutPath Data MGen Args.
pose proof(reached_trans _ _ _ _ _ _ AtH Inner)as Path.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as Visit.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ CutPath)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(before_mark_clock _ _ _ _ _ CutPath)as(w & RunW & L).
unfold funds_setup in Prefix;rewrite Prefix in RunW;injection RunW as <-.
lia. }
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) En:globals h=globals a);exact(proj1(proj1 Ex))).
exact(proj1(generic_publication_records input ctxt s0 k lower en mid ev rec
D Visit (path_mapped _ _ _ _ M Visit) (proj2(proj2 Ien)) Fr Gap (proj1(proj1 Ien))
(or_intror Rows) U P (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Path Body Call)) Call)
base Rows (launch_from_prefix h pre v en ev (w2n op) base tgt Lop
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site AtH)) Fr Ev Prefix CutPath Inner Data MGen Args
(Success h AtH En pre Prefix Time))).
Qed.
End Qz2f80.

Module Qz2f81.
Import Qz2f69.
Import Qz12ab Qz12bc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz223b Qz22eb Qzf0c Qz3 Qz188a Qz44f Qz1a9 Qzde Qz480 Qz127b Qz23 Qz24f3 Qz18 Qz2ac Qz2e7e Qz2f68 Qz5d5 Qz81 Qz54 Qz2f80 Qze3 Qze97 Qz5 Qz1e Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_sender_fields input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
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
paid_success_duties a op ev lower msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
destruct(receipt_sender_tables input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables & Journal & Key).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
assert(Base:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
exact(conj(N.le_trans _ _ _ Base(proj1 Lay))(conj Tables(conj Journal Key))).
Qed.
End Qz2f81.

Module Qz2f82.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz223b Qz2240 Qz1b56 Qzf0c Qzd4 Qz3 Qzf6f Qz1 Qz2e76 Qz188a Qz1a9 Qzde Qz12fd Qz480 Qz473 Qz24f3 Qz1f22 Qz18 Qz2ac Qz2e9d Qz2e99 Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz2f54 Qze3 Qz5 Qz1e Qz173 Qz207b Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_nested_word input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
calls_here site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(funds_setup op)e site v ->
Qz81.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->finish_or_error res ->
gas_cell fin msg 32=gas_cell v msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(cut_invocation_anchor a u e v fin funds_mark _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:nested_getter site=true).
{ unfold nested_getter;rewrite No;destruct site;cbn[calls_here]in Here0;try contradiction;destruct Here0 as[-> _];reflexivity. }
destruct(getter_origin _ _ _ _ (proj1 M)(getter_roots op Op)Rv Mk)as(q0 & x & av & ls & rt & At & Here & Enter & ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fc Look)as Eq;subst site.

assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(fixed_paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0 (strlit "ext_code_of") av (function_body guestFn_ext_code_of) ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx (or_introl eq_refl) Here Enter)
as(key & _ & _ & Ien & Addr & Target).
set(en:=set_locals ls(dec_clock x))in *.
refine(receipt_lookup_word input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved (reached_trans _ _ _ _ _ _ Site Rp) Lz Mv Entry Run Fl Floor Ien (or_intror Target) _).
destruct Here0 as(_ & <-).
destruct Entry as(vals & Av & L & _).
change(extra.OPT_MMAP (eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _;reflexivity|discriminate L].
Qed.
End Qz2f82.

Module Qz2f83.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2377 Qz223b Qz22eb Qz2240 Qz1b56 Qzf0c Qzd4 Qz3 Qzf6f Qz1197 Qze05 Qz2e76 Qz188a Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz480 Qz127b Qz473 Qz24eb Qz24f3 Qz1bee Qz1f22 Qz18 Qz186f Qz872 Qz2ac Qz2ead Qz2ea0 Qz2e77 Qz5d5 Qze1 Qz31e Qz81 Qz54 Qz55 Qz2f82 Qz2f54 Qze3 Qze97 Qz5 Qz1cf9 Qz1e Qz173 Qz207b Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_alive_word input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(funds_setup 241)e site x ->rjbL e ev rec x ->
Qz81.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
gas_cell fin msg 32=gas_cell x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Live Enter Run Fl.
destruct(cut_invocation_anchor a u e x fin funds_mark _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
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
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter)as Arg.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Live)))as(sp & Spen & SpLo & SpRec).
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(alive_sender_effect input ctxt s0 k inner fin rv lower ev sp bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U Saved Run Lz Floor _ Order (proj1 Range)(proj2 Range)
Arg Ien Spen (proj1 Fe) ltac:(lia))as(_ & (Keep & _) & _).
exact Keep.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.

Lemma paid_account_words input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->
calls_here site f args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->rjbL e ev rec x ->
Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(handler_setup_writer f W Ne Nw);contradiction.
- intros x p ls rt r z At _ En Run Fl.
destruct(sender_site site)eqn:Yes.
+ exact(paid_sender_site_word input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+ exact(paid_nested_word input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(paid_alive_word input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End Qz2f83.

Module Qz2f84.
Import Qz477.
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
Import Qzd4 Qz3 Qz188a Qzde Qz2c8 Qz127b Qz1b4b Qz473 Qz1b4d Qz24ee Qz1bee Qze0 Qz18 Qz872 Qz2c Qz2ac Qzf57 Qz31e Qz81 Qz479 Qz55 Qz2f3b Qz1d07 Qz1cc Qz5 Qz1e Qz1895 Qz63.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem quiet_handler_after_prefix base off (start e t:S) f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall pre rr,evaluate(started_prefix(function_body f0),e)=(rr,pre) ->
launch_flow rr ->launch_cell e ev rec base off pre) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body f0,e)=(r,t) ->finish_or_error r ->
(forall en mid flag,reached(function_body f0)e(function_body guestFn_generic_call)en ->
rjbL e ev rec en ->quiet_generic_arguments en ->
evaluate(function_body guestFn_generic_call,en)=(flag,mid) ->finish_or_error flag ->
gas_cell mid base off=gas_cell en base off) ->
gas_cell t base off=gas_cell e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc PrefixCells Sx Bf Ba Run Fl Generic.
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1b4b.after_started))
by(destruct Kind as[->| ->];reflexivity).
assert(Prefix:forall pre en:S,evaluate(started_prefix(function_body f0),e)=(None,pre) ->
memory_globals pre=memory_globals en ->launch_cell e ev rec base off en).
{ intros pre en Pre Data.
destruct(PrefixCells pre None Pre Logic.I)as(Ipre & Slot).
split;[exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre)|].
unfold gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en);exact Slot. }
destruct r as[[| | | |ret|tag err|evt]|];try contradiction Fl.
- destruct(checked_call_post op _ e t ret Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & Inner & Call & Qg & One & Fp & Mp & Tail & End).
destruct(Prefix pre en Pre Data)as(Ien & Slot).
rewrite <-Slot,<-(Generic en mid _ Inner Ien Qg Call Logic.I).
destruct(classic(flag=ValWord(n2w 1)))as[Success|Rej].
+ unfold gas_cell;now rewrite(f_equal (@memory 64 _) (One Success):memory t=memory mid).
+ pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap (proj1(proj1 Ien)) Call Rej)as(_ & Bm).
assert(Sp:executing_stack_state post ev rec)by exact(executing_stack_data mid post ev rec(f_equal (@memory_globals HostMemory.HostMemory)Fp)(proj1 Bm)).
destruct(launch_cell_slot post ev rec base off Fe Gap Sp Loc)as(Cls & _ & Words & Apart & _).
unfold gas_cell;rewrite(f_equal (@memory 64 _)End:memory t=memory fin),<-(f_equal (@memory 64 _)Fp:memory post=memory mid).
exact(stack_phrase_kept _ post fin ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Logic.I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(checked_throw op _ e t err Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & Inner & Qg & Throw & End)].
+ exact(proj2(PrefixCells t _ Early eq_refl)).
+ destruct(Prefix pre en Pre Data)as(Ien & Slot).
rewrite <-Slot,<-(Generic en mid _ Inner Ien Qg Throw eq_refl).
unfold gas_cell;now rewrite(f_equal (@memory 64 _)End:memory t=memory mid).
Qed.

Theorem quiet_handler_target_at base off (start e t:S) f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(launch_cell e ev rec base off)site f args) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body f0,e)=(r,t) ->finish_or_error r ->
(forall en mid flag,reached(function_body f0)e(function_body guestFn_generic_call)en ->
rjbL e ev rec en ->quiet_generic_arguments en ->
evaluate(function_body guestFn_generic_call,en)=(flag,mid) ->finish_or_error flag ->
gas_cell mid base off=gas_cell en base off) ->
gas_cell t base off=gas_cell e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Sx Bf Ba Run Fl Generic.
assert(Ie:launch_cell e ev rec base off e)by(exact(conj(conj(conj Sx(fun a _=>eq_refl))(conj Bf Ba))eq_refl)).
refine(quiet_handler_after_prefix base off start e t f0 ev rec r Kind Cs Root M Fe Gap Loc _ Sx Bf Ba Run Fl Generic).
intros pre rr Pre Flow.
exact(quiet_prefix_target_at base off start e pre e f0 ev rec rr Kind Cs Root M Fe Gap Loc Writers Ie Pre Flow).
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Qzd4 Qz3 Qz1 Qz206b Qz2ee Qz188a Qz1a9 Qzde Qz2c8 Qz127b Qz473 Qz24ee Qz1bee Qz18 Qz872 Qz2c Qz10 Qzf57 Qz1c17 Qz31e Qz81 Qz479 Qz54 Qz55 Qz2ef5 Qz2f3b Qz2f84 Qz1d07 Qz1cc Qz165f Qze3 Qz5 Qz1e Qzc Qz12c1 Qze63 Qz63.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem quiet_dispatch_target_at base off (start s t:S) ev rec op:
(op=244 \/op=250) ->panSem.code start=guest_table ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call s(function_body f0)e ->reached Qz1e.entry_call start(function_body f0)e ->
state_frame e=state_frame(dispatch_entry s(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args) ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call s(function_body f0)e ->reached Qz1e.entry_call start(function_body f0)e ->
state_frame e=state_frame(dispatch_entry s(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(launch_cell e ev rec base off)site f args) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(forall h en mid flag,reached frame_dispatch_call s(function_body guestFn_generic_call)en ->
quiet_path s en ->memory_globals h=memory_globals s ->rjbL h ev rec en ->quiet_generic_arguments en ->
evaluate(function_body guestFn_generic_call,en)=(flag,mid) ->finish_or_error flag ->
gas_cell mid base off=gas_cell en base off) ->
gas_cell t base off=gas_cell s base off.
Proof.
intros Op Cs Root Fetch M Fe Gap Loc Sx Bf Ba WW WT Call Generic.
pose proof(reached_dispatch_entry frame_dispatch_call s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
destruct(launch_body_k2 op Op)as(f0 & Kind & Fb).
assert(Tr:forall h,state_frame h=state_frame(dispatch_entry s(n2w op)) ->
memory_globals h=memory_globals s /\mapped h /\executing_stack_state h ev rec /\placed_frame_buffer h ev /\guest_arenas h).
{ intros h En.
assert(MGh:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(state_frame h));rewrite En;exact M|split;[exact(executing_stack_data s h ev rec MGh Sx)|split;[exact(buffer_data_transfer s h ev MGh Bf)|]]]].
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct(launch_cell_slot s ev rec base off Fe Gap Sx Loc)as(_ & Hand & _).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w op) k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(call_handler_return _ s _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
assert(Keep:gas_cell t' base off=gas_cell h base off).
{ refine(quiet_handler_target_at base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun Logic.I _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:gas_cell z base off=gas_cell s base off).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
exact Slot.
- destruct(call_handler_exception _ s _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
assert(Keep:gas_cell t' base off=gas_cell h base off).
{ refine(quiet_handler_target_at base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun eq_refl _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:gas_cell z base off=gas_cell s base off).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
destruct(launch_throw_light start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St & Ot) & Bt).
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals HostMemory.HostMemory)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold gas_cell;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Words _ Hand);exact Slot.
Qed.
End Qz2f85.

Module Qz2f86.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf0c Qzd4 Qz3 Qzf6f Qz2e96 Qz2e76 Qz188a Qz1a9 Qz4a Qzde Qz2c8 Qz206d Qz24f3 Qz24ee Qz1f22 Qz18 Qz872 Qz5d5 Qz31e Qz81 Qz479 Qz54 Qz1cc Qze97 Qz5 Qz1e Qzf73 Qz2072 Qz1345 Qz2f26 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma quiet_target_writers input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->launch_fn op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(launch_target e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Lay Links W1 W2 P Cb W Ne Here.
intros x p ls rt r z At (Ix & Ptr) Enter Body Fl.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
- pose proof(early_handler_warm a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site)as Seeds.
assert(Seed:forall x1 p1 ls1 rt1,reached(started_prefix(function_body f0))e site x1 ->
Qz81.entry_call x1(strlit "warm_address")args p1 ls1 rt1 ->warm_seeds rec(set_locals ls1(dec_clock x1)))
by(intros x1 p1 ls1 rt1 Path Inv;exact(Seeds x1 args p1 ls1 rt1 Path Here Inv)).
split.
+ exact(warm_inv_anch input ctxt s0 k lower a u e e ev rec started_mark(function_body f0)site args D U Saved Site Rd DRun Low Fe Gap Here Seed x p ls rt r z At Ix Enter Body Fl).
+ rewrite <-Ptr;unfold gas_cell.
apply(warm_inv_above _ e e ev rec site args M Fe Gap Here Seed x p ls rt r z At (conj(proj1 Ix)(proj1(proj2 Ix))) Enter Body Fl).
destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(early_handler_target input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)as(Iz & Slot).
exact(conj Iz(eq_trans Slot Ptr)).
Qed.
End Qz2f86.

Module Qz2f87.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf0c Qzd4 Qz3 Qzf6f Qz2e96 Qz2e76 Qz188a Qz1a9 Qz4a Qzde Qz2c8 Qz206d Qz24f3 Qz24ee Qz1f22 Qz18 Qz872 Qz5d5 Qz31e Qz81 Qz479 Qz54 Qz1cc Qze97 Qz5 Qz1e Qzf73 Qz2072 Qz1345 Qz2f26 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz1bee Qz473 Qz2f3b Qz1ef4 Qzf0d Qz2f85 Qz2f86 Qz2f7b Qz2ac Qz127b Qz23 Qz2ef7 Qz2e97 Qz186f Qz2c Qz12c1 Qze3.

Definition quiet_setup_word {F}(a:state 64 F) ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached frame_dispatch_call a(function_body f0)e ->state_frame e=state_frame a ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL e ev rec x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->gas_cell z msg 32=gas_cell x msg 32.

Lemma quiet_launch_word base off input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
((base=ev /\off=112) \/
(base=msg /\off=32 /\receipt_root a msg /\
(exists owns,runtime_tables_owning a bs tx msg fence first owns) /\quiet_setup_word a ev rec msg)) ->
gas_cell u base off=gas_cell a base off.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Mode.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached Qz1e.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(early_handler_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(warm_inv_anch input ctxt s0 k lower a u e e ev rec started_mark(function_body f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(early_handler_warm a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(Loc:launch_location ev base off).
{ destruct Mode as[Ptr|(-> & -> & Root & _)];[left;exact Ptr|right;exact(receipt_root_low a msg Root)]. }
refine(quiet_dispatch_target_at base off start a u ev rec op Lop(proj1 M)Site Fa Ma Fr Gap Loc Ex Pb Arena WWcb _ Body _).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct Mode as[(-> & ->)|(-> & -> & _ & _ & Writer)].
2:{ intros x p ls rt r z At (Ix & Slot) Enter Run Flow.
split;[exact(WWcb e f0 Kind Rl Re Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)|].
exact(eq_trans(Writer e f0 Kind Rl Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)Slot). }
exact(quiet_target_writers input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena RM Lay Links W1 W2 Cbk Wm Ne Here). }
intros h en mid flag At Path _ Live Quiet Run Flow.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(generic_exit_pointer_at base off en mid h ev rec flag Me Fr Loc Gap Live Run Flow).
intros ->.
destruct(generic_publication_layout input ctxt s0 k lower en mid ev rec D
(reached_trans _ _ _ _ _ _ Site At)Me (proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet) U P
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Run))Run)
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & RootKeep & Parent & _).
destruct Mode as[(-> & ->)|(-> & -> & _ & (owns & R) & _)].
- exact Parent.
- exact(RootKeep Quiet a (proj1 Ma) Site Path bs tx msg fence first owns R).
Qed.

Lemma quiet_call_pointer input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2.
exact(quiet_launch_word ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 (or_introl(conj eq_refl eq_refl))).
Qed.
End Qz2f87.

Module Qz2f88.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz1 Qz2e96 Qz2e76 Qz2e75 Qz188a Qzd7b Qz1a9 Qz4a Qzde Qz8b1 Qz473 Qz1f22 Qzf45 Qz18 Qz872 Qz2071 Qz2ac Qz3d2 Qz31e Qz81 Qz54 Qzed2 Qz1cc Qze97 Qz1cfb Qz5 Qz670 Qzc08 Qzf73 Qz173 Qz2072 Qz26a0 Qz207b Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Lemma setup_warm_recipient {F}(y z:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first addr v:
mapped y ->active_child y ev ->frame_record ev ->
root_driver_memory y bs pl rows n bo arr tx log builder msg fence first ev ->
has_word y(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,y)=(Some(panSem.Return v),z) ->
gas_cell z msg 32=gas_cell y msg 32.
Proof.
intros Mx Act Fr (a & b & RM & (fl & Rows) & Links) Key Run.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).

pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _ & Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(gas_cell y msg 152=Word(table_address peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(reusable_address_unique y hp hp a peer (proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
pose proof(Bounds fence (w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Low & Span & Top).
assert(Away:apart_from (fun c len=>c=fence /\len=w2n first-w2n fence)a).
{ intros c len d n0 (-> & ->) Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(warm_address_keeps_segment y z ev hp a addr v fence (w2n first-w2n fence) Mx Act
(conj (scalar_frame_access y ev 168 Mx Fr ltac:(lia) eq_refl) S168) Key(proj1 Row)Hp Lim Run
Low Span Top (proj1(apart_as_segments _ _)Away _ _ (conj eq_refl eq_refl)) _ _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem quiet_warm_recipient (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->launch_fn op=f0 ->
mapped e ->state_frame e=state_frame(dispatch_entry s(n2w op)) ->
frame_record ev ->executing_stack_state s ev rec ->guest_arenas s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->
inner_read_setup (setup_prefix op)z P) ->
forall site x args p ls rt,reached(started_prefix(function_body f0))e site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
destruct(early_handler_warm s e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter)
as(_ & _ & _ & addr & _ & _ & _ & _ & _ & Addr & _).
subst f0.
pose proof(setup_at_entry s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe (or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(early_cost op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(early_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(wcall_here _ _ _ Here eq_refl))as(Px & Kx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(message_setup_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
as(_ & _ & (Ev & _) & _ & Root).
exact(setup_warm_recipient (set_locals ls(dec_clock x)) t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.

Import Qz127b Qz12c1 Qz1bee Qz24f3 Qz2f87 Qz5d5 Qz1e Qz23 Qz186f Qz2e97 Qze3.
Definition quiet_code_word {F}(a:state 64 F) ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached frame_dispatch_call a(function_body f0)e ->state_frame e=state_frame a ->
forall site f args,(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->calls_here site f args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL e ev rec x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->gas_cell z msg 32=gas_cell x msg 32.

Lemma quiet_setup_recipient input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
quiet_code_word a ev rec msg ->quiet_setup_word a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Code e f0 Kind Rl Fe site f args (handler_setup_writer f Wm Ne Nw) Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros x p ls rt r z At _ Invo Run Flow.
exact(quiet_warm_recipient a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Invo r z Run Flow).
Qed.
End Qz2f88.

Module Qz2f89.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz223b Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz2e76 Qz188a Qz1a9 Qzde Qz2c8 Qz12fd Qz480 Qz23 Qz473 Qz24f3 Qz1f22 Qz18 Qz872 Qz2071 Qz2ac Qz2e77 Qz2e9c Qz2e9b Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz2f67 Qz2f80 Qz2f88 Qze3 Qze97 Qz5 Qz1e Qzf73 Qz173 Qz207b Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Theorem funds_warm_recipient (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->opcode_decl op=f0 ->
mapped e ->state_frame e=state_frame(dispatch_entry s(n2w op)) ->
frame_record ev ->executing_stack_state s ev rec ->guest_arenas s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
inner_read_setup (funds_setup op)e P ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(setup_at_entry s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(funds_scan op Op)as(Cut & Only & Scan & _).
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Scan).
assert(Code:inner_read_setup (funds_rest op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh (reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(paid_warm_cost op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(paid_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(wcall_here _ _ _ Here eq_refl))as(Px & Kx).
destruct(paid_handler_warm s e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl M En Fe Sx Ba RM Links W1 W2 J Cb site x args p ls rt At Here Enter)
as(_ & _ & _ & addr & _ & _ & _ & _ & _ & Addr & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(message_setup_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
as(_ & _ & (Ev & _) & _ & Root).
exact(setup_warm_recipient (set_locals ls(dec_clock x)) t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.

Definition paid_read_duties {F}(a:state 64 F) (op:N) ev rec root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
funds_word h op ev rec root 32 site f args.
Lemma paid_warm_duties input ctxt s0 k lower (a u:state 64 HostMemory.HostMemory) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
paid_read_duties a op ev rec msg ->paid_writer_duties a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Other e Rl En site f args W Ne Nw Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me En Fr Gap Ex Arena Layout Links W1 W2)as Cb.
destruct Layout as(Floor & Order & Ix & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
intros x p ls rt r z At _ Invo Run Flow.
exact(funds_warm_recipient a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Me En Fr Ex Arena(proj1 Ix)Links W1 W2 J Cb site x args p ls rt At Here Invo r z Run Flow).
Qed.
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
Import Qz223e Qzf90 Qz18 Qz81 Qz5 Qz159 Qz63.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table guestAst.

(* Delegation pricing writes only fresh bytes after its code lookup. *)
Lemma price_older_word {F}(s t:state 64 F) ret q:
mapped s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,Qz81.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
guest_arenas z /\(exists hp,heap_ptr_at z hp /\w2n q+8<=w2n hp) /\memory z q=memory s q) ->
memory t q=memory s q.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>guest_arenas z /\(exists hp,heap_ptr_at z hp /\w2n q+8<=w2n hp) /\memory z q=memory s q).
refine(proj2(proj2(price_suffix s t ret P M Run _ (fun x H=>proj1 H) _ Code))).
- intros x y G _ _ H;unfold P,guest_arenas,arena_pointers,heap_ptr_at in *.
rewrite(f_equal snd G:globals y=globals x),(f_equal fst G:memory y=memory x);exact H.
- intros x y (hp & stop & [H T Al [Lo Hi] _ _ _ _ Keep] & Keys & _)
((p & fp & sp & (Ptr & Fp & Sp) & L & _ & A & B & C & _ & Align) & (v & V & Fit) & Eq).
unfold heap_ptr_at in H,V;rewrite H in Ptr,V;injection Ptr as <-;injection V as <-.
split.
+ exists stop,fp,sp;split.
* unfold arena_pointers;rewrite (Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr")) by discriminate;exact(conj T(conj Fp Sp)).
* change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+ split;[exists stop;exact(conj T(N.le_trans _ _ _ Fit Lo))|exact(eq_trans(Keep q Fit)Eq)].
Qed.
End Qz2f8a.

Module Qz2f8b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235b Qzf0c Qzd4 Qz3 Qzf6f Qz1 Qz1197 Qzf90 Qz318 Qz188a Qz1a9 Qz4a Qzde Qz12fd Qz127b Qz23 Qz12bc Qz2e73 Qz2e97 Qz473 Qz24f3 Qz24f2 Qz24ed Qz1bee Qz1f22 Qz18 Qz186f Qz2ac Qz5d5 Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz22b8 Qz2f8a Qz2f88 Qz1cc Qze3 Qze97 Qz5 Qz1e Qzf73 Qz173 Qz2072 Qz207b Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz2c8 Qz872 Qzfc Qz1b56 Qz480 Qz2386 Qz2e77 Qz2f89 Qz2f67.
Lemma launch_delegation_recipient mark input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(((op=244 \/op=250) /\launch_fn op=f0 /\mark=started_mark) \/
((op=241 \/op=242) /\opcode_decl op=f0 /\mark=funds_mark)) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall site x args p ls rt r z,reached(before_mark mark(function_body f0))e site x ->
calls_here site(strlit "calculate_delegation_cost")args ->
Qz81.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 site x args p ls rt r z At Here Enter Run Flow.


assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Shapes:forallb(excluded_entry(wrong_price op)outside_price)(functions guestAst)=true /\
excludes_site(wrong_price op)outside_price(before_mark mark(function_body f0))=true).
{ destruct Kind as[(Op & <- & ->)|(Op & <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(masked_operand_name op)]).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[wrong_price]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
assert(Price:price_entry_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
has_word x(masked_operand_name op)(ev+n2w 240)%w).
{ destruct Kind as[(Op & <- & ->)|(Op & <- & ->)].
- exact(setup_price_reached op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(paid_price_reached op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px & IxX & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(call_site_child x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Enter as(vs0 & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(price_error_free en z ex(proj1 Mx)Run). }
refine(price_older_word en z rv (msg+n2w 32)%w Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached frame_dispatch_call a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:has_word en(strlit "addr")orig).
{ destruct Enter as(vs & Args & Look & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx:code en=guest_table) Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in *.
pose proof(lookup_indexes_data x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm & Cache & Idx).
pose proof(reached_ext_records input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig
D (reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Rm Cache Idx Order Arg0 (proj1 Range)(proj2 Range) Body)as(Keep & _).
pose proof(inner_ext_setup input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Fe ltac:(lia)
(message_setup_same x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
(lookup_indexes_data x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl) Order Arg0 (proj1 Range)(proj2 Range) Body)
as(Arena & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & _ & _ & Fit & Top & _) & _).
split;[exact Arena|split;[exists hp;split;[exact H|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|exact Keep]].
Qed.

Definition quiet_external_word {F}(a:state 64 F) ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached frame_dispatch_call a(function_body f0)e ->state_frame e=state_frame a ->
forall site args,calls_here site(strlit "ext_code_of")args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL e ev rec x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->gas_cell z msg 32=gas_cell x msg 32.

Lemma quiet_priced_recipient input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
quiet_external_word a ev rec msg ->quiet_code_word a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne.
destruct Wm as[->| ->].
- exact(Code e f0 Kind Rl Fe site args Ne).
- rename Ne into Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(launch_delegation_recipient started_mark input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low (or_introl(conj Op2(conj Lf eq_refl))) Me Fe' Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.

Definition paid_unpriced_duties {F}(a:state 64 F) (op:N) ev rec root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->calls_here site f args ->
funds_word h op ev rec root 32 site f args.
Lemma paid_priced_duties input ctxt s0 k lower (a u:state 64 HostMemory.HostMemory) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
paid_unpriced_duties a op ev rec msg ->paid_read_duties a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Nw Here.
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Nprice].
2:{ exact(Other e Rl En site f args W Ne Nw Nprice Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(launch_delegation_recipient funds_mark input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low (or_intror(conj Op(conj eq_refl eq_refl))) Me En Fr Gap Ex Arena Layout Links W1 W2
site x args p ls rt r z At Here Invo Run Flow).
Qed.
End Qz2f8b.

Module Qz2f8c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf0c Qz3 Qze05 Qz2e96 Qz188a Qz1a9 Qzde Qz12fd Qz127b Qz23 Qz2e97 Qz24f3 Qz1f22 Qz18 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz22b8 Qz2f8b Qz1cc Qze3 Qze97 Qz5 Qz1e Qz173 Qz2072 Qz207b Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qzd4 Qz24f0 Qz473 Qz2e99 Qz2e77 Qz2f67 Qz480 Qz1b56 Qz223b Qz2c8 Qz872 Qz31e Qz1bee.
Lemma external_site_recipient input ctxt s0 k lower (x z:S) bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl (key & Floor & Order & (R & C & Idx) & Addr & Lookup).
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(proj1(reached_ext_key_records input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.

Lemma quiet_external_recipient input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
quiet_external_word a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2
e f0 Kind Rl Fe site args Here x p ls rt r z At Ix Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf);subst f0.
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e _ op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 eq_refl Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(cut_invocation_anchor a u e x z started_mark _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz & Rp).
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(external_site_recipient input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Me At) Enter Run Fl _).
exact(fixed_early_handler_seed input ctxt s0 k lower op' e x ev rec bs pl rows n bo arr tx log builder msg fence first
site (strlit "ext_code_of") args p ls rt D U P Op2 Me Fr Floor Order J Cbk Re At Lx (or_introl eq_refl) Here Enter).
Qed.

Definition paid_account_duties {F}(a:state 64 F) (op:N) ev rec root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->calls_here site f args ->
funds_word h op ev rec root 32 site f args.
Lemma paid_external_duties input ctxt s0 k lower (a u:state 64 HostMemory.HostMemory) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
paid_account_duties a op ev rec msg ->paid_unpriced_duties a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Other e Rl Fe site f args W Ne Nw Np Here.
destruct(classic(f=strlit "ext_code_of"))as[->|Nx].
2:{ exact(Other e Rl Fe site f args W Ne Nw Np Nx Here). }
intros x p ls rt r z At _ Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz & Rp).
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind) Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(external_site_recipient input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Me At) Enter Run Fl _).
exact(fixed_paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first
site (strlit "ext_code_of") args p ls rt D U P Op Me Fr Floor Order J Cbk Re At Lx (or_introl eq_refl) Here Enter).
Qed.
End Qz2f8c.

Module Qz2f8d.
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
Import Qz1c5b Qz2a47 Qz22f7 Qz1862 Qz2244 Qz24c6 Qz3 Qz1 Qz44f Qz12bc Qz186f Qz1c51 Qz5d5 Qz81 Qzf19 Qz2f53 Qz203d Qze3 Qze99 Qze97 Qz5 Qz670 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem receipt_getter_packet sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey & BlockKey)].
{ assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) L)as(Tx & Bl).
exact(launch_account_packet sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time (proj1 Ix) Sponge key Tx Bl Ka). }
set(G:=fun u:state 64 HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
assert(Pair:G t /\packet_reservations s t bs tx msg fence first sel).
{ refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>G u /\packet_reservations s u bs tx msg fence first sel)
D Visit(reached_root _ _)(conj(proj1 Ix)(packet_reservations_frame s s _ _ _ _ _ sel eq_refl)) _ _ _ _ Run).
- intros u v E (R & A);split.
+ exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
+ exact(packet_reservations_trans s u v _ _ _ _ _ sel A (packet_reservations_frame u v _ _ _ _ _ sel E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ refine(packet_reservations_trans s u v _ _ _ _ _ sel A _).
intros X Ox;split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next Ox Fr)|].
intros ptr len q I _ _ Cell.
destruct Ox as(q0 & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct Fr as[Ptr _ _ _ _ _ _ _ Keep].
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Fit ptr len I)as(_ & _ & Bound).
apply Keep;unfold contained_word in Cell;lia.
- intros en last v At Fr Ad (R & A) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
pose proof(table_resident_key_frame s en tx 8 20 key Fr TxKey)as Ty.
pose proof(table_resident_key_frame s en bs 72 20 key Fr BlockKey)as By.
split.
+ exact(proj1(local_resident_records input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key Ty By (Ad key Ka) R)).
+ exact(packet_reservations_trans s en last _ _ _ _ _ sel A
(resident_packet sel input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key Ty By (Ad key Ka) R)). }
exact(proj2 Pair).
Qed.
End Qz2f8d.

Module Qz2f8e.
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
Import Qz1d06 Qz22eb Qz2559 Qz24fa Qz3c9 Qz1899 Qz188a Qz1a9 Qzde Qz1c5a Qz1c23 Qz23 Qz12bc Qz1aff Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz2e7a Qz24f9 Qz2e79 Qz5d5 Qz81 Qz55 Qz2f53 Qz1ef4 Qz21e2 Qze3 Qz5 Qz1cf9 Qz2f02 Qz1e Qz1895 Qz4f.
Import Qz2f8d Qz670 Qzf0d Qz44f Qz1862.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem selfbalance_cell input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
forall addr,kept_class ev rec addr ->handler_outside ev rec addr ->
cellP a ev rec addr(memory a addr) ->(w2n rec<=w2n addr \/(exists root_msg,receipt_root a root_msg /\addr=(root_msg+n2w 32)%w) \/
(w2n sponge_frontier<=w2n bs /\exists owns ptr len,runtime_tables_owning a bs tx msg fence first owns /\
owns ptr len /\w2n msg+176<=w2n ptr /\contained_word ptr len addr)) ->
memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(executing_stack_floor a ev rec St)as Floor.
intros addr Clear Hand LiveCell Mode.
refine(simple_target_cell frame_dispatch_call a a u ev rec 71 addr (or_introl eq_refl) (reached_root _ _) Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _ (f_equal (@memory_globals _) E) LiveCell)as I.
destruct(readable_target_frame bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }
refine(selfbalance_fee_body frame_dispatch_call a h t ev cm target r
(fun x=>cellP x ev rec addr(memory a addr)) At Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>cellP_data x y ev rec addr _ (f_equal (@memory_globals _) Eq)) _ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(phrase_cell stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site (mid & Fee & Eq) Arg Q Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1(proj1 I))) Fr Fee Eq)as Outer.
pose proof(outer_trans a h en ev(outer_data a h ev(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom & B & Keys & Words).
pose proof(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(lookup_indexes_frame a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & Bound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(readable_account_high input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia) ltac:(lia) U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(executing_stack_high_keys en z ev rec Fr Gap Gk High (proj1 Q))as Stack.
destruct Mode as[Above|[(root_msg & RootRecord & EqAddr)|(Sponge & owns & ptr & len & R & O & Big & Cell)]].
+ exact(high_cell_step en z ev rec addr _ Fr Gap Above Q Stack High).
+ subst addr.
destruct(receipt_root_indexes a root_msg bs pl rows n bo arr tx log builder msg fence first RootRecord Ix)
as(Sponge & p & rs & count & b0 & ar & lg & tag & f0 & j & RootIx).
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(receipt_root_low a root_msg RootRecord).
pose proof(sender_index_heap ev bs p rs count b0 ar tx lg tag root_msg f0 j a en
(conj A RootIx) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as(_ & Actual).
destruct(receipt_getter_record input ctxt s0 k en z v lower bs p rs count b0 ar tx lg tag root_msg f0 j
D Hit U P Get ltac:(lia) Sponge target Query Arg Actual)as(_ & Kept & _).
exact(below_cell z ev rec _ _ LowWord Stack (eq_trans Kept(proj2(proj2 Q)))).
+ pose proof(outer_tables a en bs tx msg fence first owns R Dom B Keys (fun q H=>Words q(or_introl H)))as Re.
destruct(receipt_getter_packet (fun _ _=>True) input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Get ltac:(lia) Sponge target Query Arg (proj2 EnIx) owns Re)as(_ & Keep).
destruct R as(hp & _ & _ & _ & _ & _ & HeapTop & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr len O)as(_ & _ & Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold contained_word in Cell;change(w2n heap_limit)with scratchStart in HeapTop;lia).
exact(below_cell z ev rec addr _ LowWord Stack (eq_trans(Keep ptr len addr O Logic.I Big Cell)(proj2(proj2 Q)))).
Qed.
End Qz2f8e.

Module Qz2f8f.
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
Import Qz22eb Qzd4 Qz188a Qz1a9 Qz4a Qzde Qz12bc Qz2c Qz5d5 Qz81 Qz1ef4 Qz2f8e Qz1d07 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem selfbalance_target input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
gas_cell u ev 112=gas_cell a ev 112 /\forall root_msg,receipt_root a root_msg ->gas_cell u root_msg 32=gas_cell a root_msg 32.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
pose proof(selfbalance_cell input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Root Fetch Run Low St Fr Gap Ix T)as Both.
split.
- destruct(target_slot a ev rec Fr Gap St)as(Clear & Hand & LiveCell).
apply(Both _ Clear Hand LiveCell);left.
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros root_msg RootRecord.
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(receipt_root_low a root_msg RootRecord).
destruct(below_slot a ev rec _ Fr Gap St LowWord)as(Clear & Hand & LiveCell).
apply(Both _ Clear Hand LiveCell);right;left;exists root_msg;auto.
Qed.
End Qz2f8f.

Module Qz2f90.
Import Qz24b3 Qz2f76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206a Qz1f4d Qz1893 Qz1b9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qzf46 Qzf Qz1da Qz5d5 Qz10 Qz81 Qz5 Qz1e Qzc Qzd4 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

(* The finishing child hands control back to a known suspended frame.
   Its address slot is part of the same protected set as its operand bank. *)
Lemma cleanup_parent_target input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1e.entry_call start(cut+1) ->
saved_pair_words Qz1e.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
exists child rec parent prev rest,
current_chain x child rec ((parent,prev)::rest) /\active_child y parent /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\
observed_equal x y parent prev /\gas_cell y parent 112=gas_cell x parent 112.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:current_chain x child rec ((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
exists child,rec,parent,prev,rest;refine(conj C(conj R5(conj R6(conj Obs _)))).
apply W;right;exists 112;split;[cbn;tauto|reflexivity].
Qed.
End Qz2f90.

Module Qz2f91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1a8 Qz101e Qzd4 Qz3 Qz1a9 Qz1af Qz2e2 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz1019 Qz18 Qz101c Qz1011 Qze1 Qz31e Qz81 Qz3ce Qz3d0 Qz5 Qz1010 Qz3cb Qz3c2 Qz3b9 Qz3e0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma cannot_reach_dispatch {F} (s t:state 64 F) p:
allcalls(strlit "op_dispatch")p=[] ->lreach p s frame_dispatch_call t ->False.
Proof.
intros Absent At.
pose proof(allcalls_reach _ _ _ _ _ _ At
(conj eq_refl eq_refl:calls_here frame_dispatch_call(strlit "op_dispatch")[frame_opcode_fetch]))as Here.
now rewrite Absent in Here.
Qed.

Local Lemma reached_false_selection {F}(s t:state 64 F)g tail:
lreach(If g mark_frame_done tail)s frame_dispatch_call t ->
eval s g=Some(ValWord(n2w 0)) /\lreach tail s frame_dispatch_call t.
Proof.
intro At;destruct(lreach_if _ _ _ _ _ _ At)as[(Impossible & _)|(w & Guard & Branch)].
{ discriminate Impossible. }
destruct(bool_decide(w=n2w 0))eqn:Zero in Branch.
- apply bool_decide_spec in Zero;subst w;exact(conj Guard Branch).
- exfalso;exact(cannot_reach_dispatch s t mark_frame_done eq_refl Branch).
Qed.

Local Lemma dispatch_call_stays_at_entry {F}(s t:state 64 F):
lreach frame_dispatch_call s frame_dispatch_call t ->t=s.
Proof.
intro At;destruct(lreach_first _ _ _ _ At)as[(_ & ->)|(p & u & Edge & Rest)];[reflexivity|].
unfold frame_dispatch_call in Edge;inversion Edge;subst.
exfalso;exact(cannot_reach_dispatch _ _ frame_error_call eq_refl Rest).
Qed.

Theorem dispatch_has_iteration_cells {F}(s caller:state 64 F):
lreach frame_iteration s frame_dispatch_call caller ->
memory caller=memory s /\globals caller=globals s /\
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1).
Proof.
intro At.
change(lreach(Dec(strlit "done")One(Const(n2w 0))(Seq frame_step_select frame_finish_select))s frame_dispatch_call caller)in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Impossible & _)|(value & V & Tail)];[discriminate Impossible|].
change(Some(ValWord(n2w 0:word 64))=Some value)in V;injection V as <-.
set(ready:=before_selection s)in *.
change(lreach(Seq frame_step_select frame_finish_select)ready frame_dispatch_call caller)in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(Impossible & _)|[Selection|(next & _ & Finish)]].
{ discriminate Impossible. }
2:{ exfalso;exact(cannot_reach_dispatch next caller frame_finish_select ltac:(vm_compute;reflexivity)Finish). }
destruct(reached_false_selection ready caller _ _ Selection)as(Done & RunGuard).
destruct(reached_false_selection ready caller _ _ RunGuard)as(Running & PcDecl).
destruct(lreach_dec _ _ _ _ _ _ _ PcDecl)as[(Impossible & _)|(pc & _ & Test)];[discriminate Impossible|].
destruct(reached_false_selection _ _ _ _ Test)as(_ & ErrDecl).
destruct(lreach_dec _ _ _ _ _ _ _ ErrDecl)as[(Impossible & _)|(err & _ & Call)];[discriminate Impossible|].
pose proof(dispatch_call_stays_at_entry _ _ Call)as ->.
split;[reflexivity|split;[reflexivity|]].
intros ev rec Ev Cur.
change(eval ready(zero_guard false(strlit "cur_cont")32)=Some(ValWord(n2w 0)))in Done.
change(eval ready(zero_guard true(strlit "ev")104)=Some(ValWord(n2w 0)))in Running.
change(runnable_bit ready ev rec=1);unfold runnable_bit.
rewrite(guard_read_false ready false _ rec 32 Cur Done),(guard_read_false ready true _ ev 104 Ev Running);reflexivity.
Qed.

Lemma capped_runnable_gas {F}(s:state 64 F) n:
gas_potential s n ->n<=spill_row_cap ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
exists ev gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
gas_cell s ev 64=panSem.Word gas /\w2n gas<=200000000.
Proof.
intros Potential Cap Ready.
destruct(potential_head s n Potential)as(ev & rec & tail & Ev & Cur & _ & Rank).
pose proof(Ready ev rec Ev Cur)as Running.
change(n=frame_weight s(ev,rec)+chain_weight s tail)in Rank.
unfold frame_weight in Rank;cbn[fst snd]in Rank;rewrite Running in Rank.
destruct(gas_cell s ev 64)as[gas]eqn:Gas.
unfold cell_nat in Rank;rewrite Gas in Rank;unfold spill_row_cap in Cap.
exists ev,gas;repeat split;try assumption;lia.
Qed.
End Qz2f91.

Module Qz2f92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f01 BBCopy Qz208f Qz1f4d Qz2f91 Qzfb0 Qzd7b Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qzf46 Qzf Qz1da Qz10 Qz81 Qz54 Qz234c Qz2467 Qz2466 Qz3d0 Qz5 Qzc Qz3b9 Qz1bb6 Qz3e0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* The two units over the gas limit in spill_row_cap pay for the frame
   and its runnable bit. Cleanup cannot use the second unit. *)
Definition payment_meter {F}(x:state 64 F):=
(exists n,gas_potential x n /\n<=spill_row_cap) /\
(forall ev,active_child x ev ->len_aligned x ev).

Lemma payment_ready_from_meter {F}(x a:state 64 F):
payment_meter x ->state_frame a=state_frame x ->
(forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit x ev rec=1) ->
copy_ready a /\(forall ev,active_child a ev ->store_range_check(memory a)ev=true) /\
forall op,~packet_range_failure a op.
Proof.
intros ((n & P & Bound) & Al) Frame Ready.
assert(M:memory a=memory x)by exact(f_equal (@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal (@globals 64 _)Frame).
destruct(capped_runnable_gas x n P Bound Ready)as(ev & g & Ev & Gas & Cap).
rewrite load_cell_word in Gas;injection Gas as <-.
destruct(Al ev Ev)as(len & Len & Multiple).
rewrite load_cell_word in Len;injection Len as <-.
assert(Unique:forall e,active_child a e ->e=ev).
{ intros e A;unfold active_child in A;rewrite G,Ev in A;now injection A. }
split;[|split].
- intros e A;rewrite(Unique e A),M;unfold copy_range_check;apply andb_true_iff;split.
+ now apply N.eqb_eq.
+ now apply N.leb_le.
- intros e A;rewrite(Unique e A),M;exact(funded_store_range x ev (Al ev Ev) Cap).
- intros op(e & A & Bad);rewrite(Unique e A),M in Bad;intuition lia.
Qed.

Lemma payment_meter_ranges {F}(x y:state 64 F) j:
evaluate(frame_iteration,dec_clock x)=(None,y) ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->payment_meter x ->
copy_ready x /\forall op,~packet_range_failure x op.
Proof.
intros Run W NC Meter.
destruct(runnable_or_cleanup _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(payment_ready_from_meter x x Meter eq_refl Ready)as(C & _ & Safe).
exact(conj C Safe).
Qed.

Definition payment_meter_sites {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop):=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
~cleanup_step(dec_clock x)y j ->
forall pc(op:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w op)) ->
reached driver head frame_dispatch_call (frame_call_state(before_selection(dec_clock x))pc) ->
(List.In(w2n op)packet_ranges \/w2n op=60 \/List.In(w2n op)log_bytes) ->
payment_meter x.

Lemma payment_metered_keys {F}(start head:state 64 F) cut bs tx msg fence first Live:
payment_meter_sites start head cut bs tx msg fence first Live ->
payment_writer_keys start head cut bs tx msg fence first Live ->
payment_after_rejection start head cut bs tx msg fence first Live.
Proof.
intros Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Step x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Step;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & No & Writer & Bad & Site & u & Call & End)];[contradiction|].
destruct Writer as[In|(Range & Failure)].
- apply Step;right;exists pc,b;exact(conj Pc(conj Fetch(conj No(conj In(conj Bad(conj Site(ex_intro _ u(conj Call End)))))))).
- exfalso;exact(proj2(payment_meter_ranges x y j Run W NC
(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch Site (or_introl Range)))(w2n b)Failure).
Qed.
End Qz2f92.

Module Qz2f93.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz111f Qzd65 Qzc09 Qz2171 Qz2172 Qz107e Qz8b7 Qz1180 Qz114b Qzd4 Qz1e6f Qz114a Qz4a Qz1321 Qz18 Qz1576 Qz15bf Qz1395 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz11bf Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem payment_ancestor_registered {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_ancestor bs a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M ((hp & old & fresh & warm & L) & Cat) Sub (Before & After & Arr & End & Low) Keys Dom Byte W.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
change(w2n hp<=scratchStart)in Max.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;[assumption|lia]).
assert(G:reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & A);split;[exact R|].
intros b len x y B Seg;exact(A b len x y (Sub b len B) Seg). }
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ exact(conj H(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG(conj TG(conj Block(conj Tx(conj Warm(conj G(conj ND(fun b len B=>Bounds b len(Sub _ _ B))))))))))))))))). }
pose proof(ancestor_group_words s t bs pl rows n bo arr tx log _ fence first hp _ G Keep)as All.
destruct(ancestor_lookup_layout s t bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay Stop Al
(conj(N.le_refl _)Max) ltac:(apply Keys;cbn;tauto) ltac:(apply Keys;cbn;tauto) Dom Byte Keep)
as(_ & _ & _ & _ & _ & _ & _ & _ & BG1 & TG1 & Block1 & Tx1 & Warm1 & _).
split.
- exists hp,old,fresh,warm.
exact(conj Stop(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG1(conj TG1(conj Block1(conj Tx1(conj Warm1(conj
(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte All)(conj ND Bounds))))))))))))))).
- destruct Cat as(h & parts & records & zones & os & fs & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway).
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
assert(Full:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
assert(EqB:os=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply(All r b len a);[apply in_or_app;now left|exact S|exact C]. }
assert(Grow:w2n hp<=w2n hp)by lia.
assert(Dt:catalog_directory t hp dir parts records zones).
{ refine(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop Grow (or_introl eq_refl) ltac:(apply Keys;cbn;tauto) _).
intros b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir _ _ _ floor Lists Floor b len Piece).
unfold contained_word in C;apply Keep;[right|];lia. }
exists hp,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|split;[exact Block1|split;[exact Tx1|]]]].
assert(Key:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(apply Keys;cbn;tauto).
split;[exact(runtime_group_data_frame s t hp hp _ _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
* intros r I Case;refine(joint_ready_frame s t hp hp r _ Grow Dom Byte (fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Keep;[right|];
assert(i+8<=72)by(cbn in Off;lia);
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- apply(joint_ready_frame s t hp hp index Ready Grow Dom Byte).
intros b len a Seg C;pose proof(instance_span s hp index b len Ready Seg).
unfold contained_word in C;apply Keep;[right|];lia.
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj (N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
End Qz2f93.

Module Qz2f94.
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
Import Qzd65 Qz1ab1 Qz2171 Qz8b7 Qz1e6f Qz1a9 Qz18 Qz2ac Qz15af Qz81 Qz2f93 Qz2347 Qz15bf Qz5 Qz1e Qz159 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem payment_blockhash start a b:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 64)) ->evaluate(frame_dispatch_call,a)=(None,b) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->L a ->L b.
Proof.
intros M Site Fetch Call Sub Geo ((Reg & Links) & ev & rec & Fr & Small & Gap & Stack).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Gap Stack Bs ltac:(lia) Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[split|exists ev,rec;auto].
- exact(payment_ancestor_registered a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(path_mapped _ _ _ _ M Site) Reg Sub Geo Keys Dom Byte W).
- assert(Top:w2n fence<=w2n hp)by lia.
refine(payment_links_from_index a b bs tx msg fence first hp hp owns hp 0 (w2n bs+72)
(proj1 Reg) H _ (N.le_refl _) (or_introl Top) (or_intror eq_refl) _ _ Dom Byte (N.le_refl _) (or_intror _) _ Links).
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Sub;left;left;right;right;right;right;right;auto.
+ intros x Lw Hi _;apply W;[now right|lia].
Qed.
End Driver.
End Qz2f94.

Module Qz2f95.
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
Import Qz2176 Qz2090 Qz1a9 Qz18 Qz2ac Qz15af Qz81 Qz2347 Qz1576 Qz165c Qz15bf Qz5 Qzd2a Qz1e Qz159 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Lemma payment_catalog_interval a b:
mapped a ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
memaddrs b=memaddrs a ->be b=be a ->
(forall p,w2n pl<=w2n p ->w2n p+8<=scratchStart ->memory b p=memory a p) ->
G a ->G b.
Proof.
intros M Prefix Low Floor Arr Keys Dom Byte W (Reg & Links).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split.
- refine(registered_heap_above a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n pl)
M Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- assert(Top:w2n fence<=w2n hp)by lia. refine(payment_links_window a b bs tx msg fence first hp hp owns hp 0 (w2n pl)
(proj1 Reg) H _ (N.le_refl _) (or_introl Top) (or_intror eq_refl) _ _ Dom Byte Low (or_intror Prefix) _ Links).
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros x Lw Hi _;apply W;lia.
Qed.
End Driver.

Theorem payment_arithmetic input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes (owns:word 64->N->Prop) a b op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
read_arithmetic op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->
digit_workspace_before start pl ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
let L:=fun s=>(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s) /\driver_stack_placed s in
L a ->L b.
Proof.
intros D start M Site Ar Fetch Call Digit Prefix Low Floor Arr L (Reg & Stack).
destruct(arithmetic_interval input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(St & Keys & _ & _ & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exact(conj(payment_catalog_interval bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b
(path_mapped _ _ _ _ M Site) Prefix Low Floor Arr Keys Dom Byte W Reg)St).
Qed.
End Qz2f95.

Module Qz2f96.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qz1576.
Import Qzd65 Qzdef Qzc09 Qz10d5 Qz107e Qz8b7 Qz1180 Qz17c Qz15c6 Qz1e6f Qz114a Qz1a9 Qz6ad Qz152c Qz1aad Qz1321 Qz18 Qz2ac Qz15af Qz81 Qz2347 Qz15bf Qz1342 Qz165b Qz15c5 Qze99 Qze97 Qz5 Qz670 Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71 Qz22e7.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Theorem payment_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
(forall hp,heap_ptr_at s hp ->w2n hp<=scratchStart ->driver_stack_placed s ->driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=fun u=>(registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u) /\driver_stack_placed u in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub End (_ & _ & _ & TxEnd & Low) Live ((Reg & Links) & Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(block_key_address bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
split;[split|exact Post].
2:{ refine(payment_links_window s t bs tx msg fence first hp hp owns (block_key_address bs) 64 (w2n bs)
G H Stop (N.le_refl _) ltac:(right;split;lia) (or_introl Own) _ _ Dom Byte (N.le_refl _) (or_intror Prefix) _ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold segment_apart in Far.
destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al (conj(N.le_refl _)Max) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte (RowWords _ Group)).
- refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.

Theorem payment_tload input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=fun u=>(registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u) /\driver_stack_placed u in
Live s ->Live t.
Proof.
intros D start M0 Site Fetch Call Sub End Geo Live State.
refine(payment_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes
D M0 Site _ Call Sub End Geo State).
intros hp H Max (ev & rec & Fr & Small & Gap & Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct State as(((G & _) & _) & _).
destruct G as(h & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first h old fresh warm owns)in L.
destruct L as(Ptr & _ & HeapMax & BL & TL & MF & Fst & Limit & Bs & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Geo as(_ & _ & _ & TxEnd & Low).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia) ltac:(lia) Call)as(St1 & Keys & W).

split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St1)))|split;[exact Keys|]].
intros a X Y Z;apply W;[unfold tload_keep;lia|lia].
Qed.
End Qz2f96.

Module Qz2f97.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qzd65 Qz21bc Qz2090 Qz8b7 Qz1b0b Qz1e6f Qz1a9 Qz18 Qz15af Qz81 Qz2f94 Qz2f95 Qz2f96 Qz15bf Qz5 Qzd2a Qz1e Qz8f2 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Payment.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation Live s P := ((registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first P packet bytes /\caller_table_links s) /\driver_stack_placed s).

(* A proof parameterized by the protected intervals also protects an
   independently reserved key. The registered packet does not depend
   on which other intervals are reserved. *)
Lemma payment_read_frame (s t:state 64 F):
Live s owns ->
(forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
Live s wide ->Live t wide) ->
preserves_regions s t bs tx msg fence first.
Proof.
intros (((Tables & Packet) & Links) & Stack) Pass extra Other.
set(wide:=fun p len=>owns p len \/extra p len).
pose proof(combine_runtime_regions s bs tx msg fence first owns extra Tables Other)as Both.
exists wide;split;[|intros p len H;now right].
exact(proj1(proj1(proj1(Pass wide (fun _ _ I=>or_introl I)
(conj(conj(conj Both Packet)Links)Stack))))).
Qed.
End Payment.

Theorem payment_read_reservations input ctxt s0 k a b (op:word 8)
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->
(read_arithmetic op \/w2n op=64 \/w2n op=92) ->
digit_workspace_before start pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links a) /\
driver_stack_placed a ->
preserves_regions a b bs tx msg fence first.
Proof.
intros D start M Site Fetch Call Code Digit Bl Floor Arr Sub End Geo Live.
refine(payment_read_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
destruct Code as[Ar|[Hash|Temp]].
- exact(payment_arithmetic input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op
D M Site Ar Fetch Call Digit ltac:(apply Incl,Sub;left;left;right;right;right;right;right;auto) Bl Floor Arr Init).
- unfold w2w in Fetch;rewrite Hash in Fetch.
exact(payment_blockhash bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide start a b M Site Fetch Call
(fun p len H=>Incl p len(Sub p len H)) Geo Init).
- unfold w2w in Fetch;rewrite Temp in Fetch.
exact(payment_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes
D M Site Fetch Call (fun p len H=>Incl p len(Sub p len H)) End Geo Init).
Qed.
End Qz2f97.

Module Qz2f98.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz22e9 Qzd4 Qz3 Qz1 Qz2ee Qze92 Qz1a9 Qzde Qz20c6 Qz473 Qz18 Qz1593 Qz2c Qz10 Qze93 Qz81 Qz54 Qz55 Qz234e Qz1576 Qz15bf Qz15c3 Qz165f Qz5 Qze69 Qz1cf8 Qzc Qz1577 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Variables ev rec:word 64.
Let observe:=fun s=>G s /\startup_stack s ev rec.
Lemma payment_stack_frame s t:state_frame t=state_frame s ->observe s ->observe t.
Proof.
intros Frame ((R & Links) & St);split;[split|].
- exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exact(caller_table_links_frame s t Frame Links).
- exact(startup_stack_data s t ev rec (f_equal (@memory_globals F) Frame) St).
Qed.
Local Abbreviation keep:=(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Theorem payment_dispatch_frame s t op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->observe z) ->
evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- eapply payment_stack_frame with (s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R & (Ez & Cz & Bz & Sz)).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Wu).
pose proof(proj1 (proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
eapply payment_stack_frame with (s:=u);[exact End|].
exact(conj(keep z u hp Mz Owned Room Dom Byte Ptr Keys (fun p B=>Wu p ltac:(lia)) R)Su).
Qed.

Theorem payment_balance_dispatch s t current target:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->gas_cell s ev 112=Word current ->gas_cell s current 32=Word target ->
(forall x u v,reached frame_dispatch_call s (function_body guestFn_get_account)x ->
has_word x(strlit "addr")target ->observe x ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Fetch Fit Ptr Target Getter Live Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t (n2w 71) (proj1 M) (reached_root _ _) Fetch Call)as At.
set(en:=dispatch_entry s(n2w 71))in *.
eapply payment_dispatch_frame;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct balance_route as(cost & Route).
pose proof(selected_opcode_reached frame_dispatch_call s en (n2w 71) eq_refl dispatcher cost _ Route At)as Leaf.
eapply(nullary_dispatch_frame en fin (n2w 71) selfbalance_name (function_body guestFn_op_selfbalance) r observe
(payment_stack_frame)
(ex_intro _ cost Route) balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)selfbalance_name (@nil(panSem.v 64))=Some(function_body guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached frame_dispatch_call s(function_body guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists [];auto. }
eapply(selfbalance_body_preserves _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x (_ & St);exact(proj1 St).
- intros x y E;now apply payment_stack_frame.
- intros stmt x y o0 fuel Check Mx (R & St) Run0 Flow0.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o0 Check Mx Fr St Run0 Flow0)as(St1 & Keys & Low0).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr0 & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run0)as(Dom & _ & Byte & _).
exact(conj(keep x y hp Mx Owned Room Dom Byte Ptr0 (fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low0 p(N.le_trans _ _ _ B Max)) R)St1).
- eapply payment_stack_frame with (s:=s);[reflexivity|exact Live].
Qed.
End Driver.
End Qz2f98.

Module Qz2f99.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1 Qz1a9 Qz473 Qz477 Qz18 Qz2c Qz10 Qz15af Qze93 Qz81 Qz8b8 Qz54 Qz2f98 Qz15bf Qz165f Qz5 Qze69 Qzc Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_opcode_leaf (s:state 64 F)(byte:word 8) lower:=
let entry:=dispatch_entry s(w2w byte) in
forall steps dest fn args ret,dispatch_route(w2w byte)dispatcher=Some(steps,Some(Seq (panLang.Call dest fn args)(panLang.Return ret))) ->
reached frame_dispatch_call s (panLang.Call dest fn args) entry ->
forall res z,evaluate(panLang.Call dest fn args,entry)=(res,z) ->launch_flow res ->lower<=clock z ->L entry ->L z.

Lemma payment_leaf_frame s t:state_frame t=state_frame s ->L s ->L t.
Proof.
intros Same (Reg & ev & rec & Fr & Small & Gap & Stack).
destruct(payment_stack_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same (conj Reg Stack))as(G0 & S0).
split;[exact G0|exists ev,rec;auto].
Qed.

Lemma payment_leaf_result s (byte:word 8) lower cost p r z:
let en:=dispatch_entry s(w2w byte) in
payment_opcode_leaf s byte lower ->dispatch_route(w2w byte)dispatcher=Some(cost,Some p) ->
dispatcher_leaf p=true ->reached frame_dispatch_call s p en ->
evaluate(p,en)=(r,z) ->finish_or_error r ->lower<=clock z ->L en ->L z.
Proof.
intros en Leaf R Check Here Exec Flow Cut Start.
destruct p;try discriminate Check.
- destruct p1;try discriminate Check;destruct p2;try discriminate Check.
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec;rewrite fix_clock_evaluate in Exec.
lazymatch type of Exec with context[evaluate(?q,en)]=>set(call:=q)in * end.
assert(At:reached frame_dispatch_call s call en)by(eapply reached_child;[exact Here|constructor]).
destruct(evaluate(call,en))as[[x|]u]eqn:E in Exec.
+ injection Exec as <- <-;exact(Leaf _ _ _ _ _ R At _ _ E Flow Cut Start).
+ assert(T:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
apply(payment_leaf_frame u z);[|exact(Leaf _ _ _ _ _ R At _ _ E Logic.I T Start)].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(eval u _) in Exec;[destruct(_<=?_)in Exec|];injection Exec as _ <-;reflexivity.
- apply(payment_leaf_frame en z);[|exact Start].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(FLOOKUP _ _),(eval en e);try destruct(andb _ _)in Exec;injection Exec as _ <-;reflexivity.
Qed.

Theorem payment_selected_dispatch s t (byte:word 8) lower:
eval s frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->payment_opcode_leaf s byte lower ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->L s ->L t.
Proof.
intros Fetch M Own Room Leaf Call Time (Reg & ev & rec & Fr & Small & Gap & Stack).
set(en:=dispatch_entry s(w2w byte)).
assert(In:List.In(N.to_nat(w2n byte))opcode_bytes)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in *;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold route_ceiling in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(dispatch_route (w2w byte) dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(dispatch_route_sound _ _ _ R en (eq_refl:has_word en(strlit "op")(w2w byte)))as(_ & Route & _).
pose proof(reached_dispatch_entry frame_dispatch_call s s t _ (proj1 M) (reached_root _ _) Fetch Call)as At.
assert(Here:reached frame_dispatch_call s p en)by exact(selected_opcode_reached _ _ en (w2w byte) eq_refl dispatcher cost _ R At).
destruct(evaluate(dispatcher,en))as[r z]eqn:Run.
assert(Flow:finish_or_error r).
{ destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (w2w byte) k (proj1 M) Fetch Call W)as(y & j & J & [(rv & Ret & _)|(exn & h & Throw & _)]).
- fold en in Ret;rewrite Run in Ret;injection Ret as -> _;exact Logic.I.
- fold en in Throw;rewrite Run in Throw;injection Throw as -> _;reflexivity. }
assert(Cut:lower<=clock z).
{ pose proof(reached_return_time _ _ _ _ At)as T;fold en in T;rewrite Call,Run in T;exact(N.le_trans _ _ _ Time T). }
assert(Start:L en).
{ destruct(payment_stack_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s en eq_refl (conj Reg Stack))as(G0 & S0).
split;[exact G0|exists ev,rec;auto]. }
pose proof(eq_sym Route)as Exec.
apply Bool.andb_true_iff in Check as[Shape _].
destruct(payment_leaf_result s byte lower cost p r z Leaf R Shape Here Exec Flow Cut Start)as(Gz & next & cursor & Record & Low & Fits & Sz).
assert(Transfer:forall y o,evaluate(dispatcher,en)=(o,y) ->finish_or_error o ->G y /\startup_stack y next cursor).
{ intros y o Eq _;rewrite Run in Eq;injection Eq as <- <-;exact(conj Gz Sz). }
destruct(payment_dispatch_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns next cursor s t (w2w byte)
Fetch M Record Low Fits Own Room Transfer Call)as(End & S1).
split;[exact End|exists next,cursor;auto].
Qed.
End Driver.
End Qz2f99.

Module Qz2f9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21bc Qz20c4 Qz208f Qz2090 Qz1f4d Qzd4 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz15aa Qzf46 Qzf Qz18 Qz1da Qz46f Qz2ac Qz10 Qz15af Qz81 Qz55 Qz234e Qz234c Qz2f78 Qz2467 Qz2f97 Qz2f99 Qz2f7a Qz2e2c Qz15bf Qz5 Qzc Qz3b9 Qz22e7.
Import Qz2f79 Qz2f01.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition payment_other_keys {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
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
(~payment_light_writer a(w2n b) ->
banked_buffer_head start y ->
(payment_launch_at a u(w2n b) ->(w2n b=240 \/w2n b=245) ->payment_key_retained a u bs tx msg fence first) /\
(~List.In(w2n b)launch_bytes ->payment_key_stack bs tx msg fence first y))).

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

(* The dispatch proof is uniform over any extra key reservation used by
   an enclosing CREATE. Other sites only ask for the original ownership. *)
Definition payment_framed_leaf (a:state 64 F) (op:word 8) lower:=
forall wide:word 64->N->Prop,(wide=owns \/payment_light_writer a(w2n op) \/
List.In(w2n op)launch_bytes) ->
(forall p len,owns p len ->wide p len) ->
payment_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower.

Definition payment_balance_protected (s:state 64 F) lower:=forall a u (op:word 8),
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
w2n op=71 ->balance_target_owned owns a ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
L a ->preserves_regions a u bs tx msg fence first.

(* The writer needs the input history only. In particular its packet
   reservation must not depend on the target stack at the next head. *)
Definition payment_writer_reservations (s:state 64 F) lower:=
forall a b (op:word 8),reached driver s frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~priced_stack_at a op ->
List.In(w2n op)packet_writers ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(payment_light_writer a(w2n op) \/List.In(w2n op)launch_bytes) ->
preserves_regions a b bs tx msg fence first.

Lemma payment_writer_at_origin (s:state 64 F) lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->balance_target_owned owns s ->
payment_balance_protected s lower ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
List.In(w2n op)packet_writers ->payment_framed_leaf a op lower) ->
payment_writer_reservations s lower.
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light.
destruct(classic(w2n op=71 /\balance_target_owned owns a))as[(Byte & Identified)|Missing].
{ exact(Balance a b op At Fetch Byte Identified E Time Live). }
destruct(payment_writer_exclusions _ Writer)as(_ & _ & Ar & _).
assert(Info:~read_arithmetic op /\w2n op<>64 /\w2n op<>74).
{ unfold read_arithmetic;cbn in Ar|-*;intuition congruence. }
destruct Info as(NotAr & Hash & Ne).
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Blob|[]]];congruence]. }
assert(Different:memory_globals a<>memory_globals s).
{
intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,active_child a ev ->active_child s ev)by(unfold active_child;now rewrite Gl).
pose proof Live as(_ & ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold cell_nat,gas_cell;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold gas_cell in *;now rewrite Mem. }
pose proof(Dispatch a b op At Fetch No NotAr Hash (or_introl Writer) Missing Operands Different E Time Origin Live Writer)as Leaf.
refine(payment_read_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
exact(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op lower Fetch
(path_mapped _ _ _ _ M At) (Incl packet bytes Owned) Room (Leaf wide (or_intror Light) Incl) E Time Init).
Qed.

Lemma payment_frame_writers (start s:state 64 F) lower (I:state 64 F->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->balance_target_owned owns s ->
payment_balance_protected s lower ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
List.In(w2n op)packet_writers ->payment_framed_leaf a op lower) ->
payment_other_keys start s (lower+1) bs tx msg fence first (fun x=>payment_history L s x /\I x) ->
payment_ready_effects start s (lower+1) bs tx msg fence first (fun x=>payment_history L s x /\I x).
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop & Other).
destruct Lx as(Lx & _).
split;[exact Pop|].
intros NC pc op Pc Fetch a No Writer Bad At b E End.
split;[intro Light|exact(Other NC pc op Pc Fetch No Writer Bad At b E End)].
assert(Time:lower<=clock b)by(rewrite End in Cut;change(lower+1<=clock b)in Cut;lia).
assert(Live:L a)by exact(payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a eq_refl (proj1 Lx)).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(TimeX:lower+1+1<=clock x)by lia.
assert(Origin:payment_origin L s a (lower+1))by(exists x;exact(conj Past(conj On(conj TimeX(conj eq_refl(proj2 Lx)))))).
exact(payment_writer_at_origin s lower M Owned Room EmptyHead TargetHead Balance Dispatch
a b op At Fetch No Writer E Time Origin Live Light).
Qed.
End Driver.

Lemma previous_payment_origin {F}(Live:state 64 F->Prop) s a lower:
payment_origin Live s a (lower+1) ->payment_origin Live s a lower.
Proof.
intros(x & Past & On & Time & Eq & Hist).
exists x;exact(conj Past(conj On(conj (N.le_trans _ _ _ (N.le_add_r _ _) Time)(conj Eq Hist)))).
Qed.
End Qz2f9a.

Module Qz2f9b.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz229a Qzd4 Qzc0c Qz1395 Qze97 Qz182e Qzf0d Qz5 Qzc08 Qz6a5 Qz159.
Open Scope N_scope.

(* A receipt and its launch view share the same root message. The two
   boundary witnesses only constrain the heap geometry. *)
Lemma receipt_creation_rebase {F}(s:state 64 F)bs tx msg fence first owns other_bs other_tx f lo key:
runtime_tables_owning s bs tx msg fence first owns ->
created_key s other_bs other_tx msg f lo key ->
created_key s bs tx msg fence first key.
Proof.
intros (hp & _ & _ & _ & P & _ & _ & _ & Lower & Middle & Upper & End & B & T & _)
(Al & Floor & X & (h & os & fs & ws & H & A & Max & Fit & _ & _ & _ & _ & Bs & Ts & Rest) & Held).
rewrite B in Bs;injection Bs as <-.
rewrite T in Ts;injection Ts as <-.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
split;[exact Al|split;[exact Floor|exists X;split;[|exact Held]]].
exists h,os,fs,ws.
exact(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj B(conj T Rest)))))))))).
Qed.
End Qz2f9b.

Module Qz2f9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f01 BBCopy Qz21bc Qz20c4 Qz208f Qz1f4d Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qzf46 Qzf Qz1da Qz46f Qz10 Qz15af Qz81 Qz234c Qz2f92 Qz2f78 Qz2f79 Qz2f9a Qz2f7a Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import Qz2eff Qz2f9b Qz2efe Qzf0d Qz3d1 Qzf2 Qzd4 Qz54 Qz182f Qz8b1.

Definition payment_creation_keys {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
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
banked_buffer_head start y ->
(w2n b=240 \/w2n b=245) ->payment_launch_at a u(w2n b) ->receipt_contract_site a u msg).

Lemma heavy_writer_range {F}(a:state 64 F) v:
List.In v packet_writers ->~payment_light_writer a v ->~List.In v launch_bytes ->
(v=60 \/List.In v log_bytes) /\~copy_ready a.
Proof.
intros In Heavy Outside.
assert(Range:v=60 \/List.In v log_bytes).
{ unfold payment_light_writer in Heavy;unfold packet_writers in In;unfold launch_bytes in Outside.
unfold log_bytes;cbn[List.In]in In,Outside|-*.
repeat destruct In as[Eq|In];try contradiction;subst v;tauto. }
split;[exact Range|intro Ready;apply Heavy;unfold payment_light_writer;tauto].
Qed.

Lemma payment_creation_keys_sound {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop):
(forall y,Live y ->exists owns,runtime_tables_owning y bs tx msg fence first owns) ->
payment_meter_sites start head cut bs tx msg fence first Live ->
payment_creation_keys start head cut bs tx msg fence first Live ->
payment_other_keys start head cut bs tx msg fence first Live.
Proof.
intros Tables Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop & New).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad At u Body End Heavy By.
split.
- intros Launch Create key Trace.
pose proof(New NC pc b Pc Fetch No Writer Bad At u Body End By Create Launch)as Contract.
destruct(Tables y Ly)as(owns & Rt).
assert(Ru:runtime_tables_owning u bs tx msg fence first owns)
by exact(preserve_reservations_frame y u bs tx msg fence first ltac:(rewrite End;reflexivity) owns Rt).
destruct(Trace msg Contract)as(b0 & tx0 & f & lo & K).
exact(receipt_creation_rebase u bs tx msg fence first owns b0 tx0 f lo key Ru K).
- intro Outside;destruct(heavy_writer_range a _ Writer Heavy Outside)as(Range & Fail).
exfalso;apply Fail;exact(proj1(payment_meter_ranges x y j Run W NC
(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch At(or_intror Range)))).
Qed.
End Qz2f9c.

Module Qz2f9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f01 BBCopy Qz208f Qzd4 Qz1ae0 Qz2f91 Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz8b1 Qz3b8 Qzf46 Qzf Qz1da Qz81 Qz54 Qz234d Qz2f92 Qz2467 Qz5 Qz1010 Qz1e Qz3b9 Qz1bb6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma payment_dispatch_lexical {F}(s t:state 64 F):
follows_route dispatch_edges frame_iteration s frame_dispatch_call t ->
lreach frame_iteration s frame_dispatch_call t.
Proof.
intros R.
assert(L:lreach frame_iteration s frame_iteration s)by constructor.
do 7 (
let q:=fresh "q" in let u:=fresh "u" in
destruct R as(q & u & D & Edge & R);injection D as <-;
destruct(child_cases _ _ _ _ Edge)as[Step|(f & args & ls & rt & Bad & _)];
[pose proof(lrs _ _ _ _ _ _ L Step)as More;clear L Step Edge;rename More into L|contradiction]).
destruct R as(_ & ->);exact L.
Qed.

Lemma payment_dispatch_ranges {F}(start a x:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start frame_dispatch_call a ->
state_frame a=state_frame x ->payment_meter x ->
copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true.
Proof.
intros Code Site Frame Meter.
destruct(recover_route _ _ _ _ start a dispatch_iteration_route Code Site)as(iter & _ & Route).
destruct(dispatch_has_iteration_cells iter a (payment_dispatch_lexical _ _ Route))as(Mem & Gl & Flag).
assert(M:memory a=memory x)by exact(f_equal (@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal (@globals 64 _)Frame).
assert(Run:forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit x ev rec=1).
{ unfold runnable_bit,cell_nat,gas_cell;rewrite <-M,<-G,Mem,Gl;exact Flag. }
destruct(payment_ready_from_meter x a Meter Frame Run)as(C & S & _).
exact(conj C S).
Qed.

Definition payment_meter_origin {F}(head:state 64 F) lower (Live:state 64 F->Prop):=
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->live_history Live head x ->
forall a(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(List.In(w2n op)packet_ranges \/w2n op=60 \/List.In(w2n op)log_bytes) ->payment_meter x.

Lemma payment_origin_sites {F}(start head:state 64 F) lower bs tx msg fence first Live:
payment_meter_origin head lower Live ->
payment_meter_sites start head (lower+1) bs tx msg fence first (payment_history Live head).
Proof.
intros Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc op Pc Fetch Site Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Meter x Past On ltac:(lia) (proj2 Lx) (frame_call_state(before_selection(dec_clock x))pc) op eq_refl Site Fetch Range).
Qed.
End Qz2f9d.

Module Qz2f9e.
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
Import BBCall Qz2075 BBCopy Qz2078 Qz1f4d Qz2f46 Qz206b Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz127b Qz2ef3 Qzf46 Qzf Qz1da Qz1374 Qz46f Qz5d5 Qz10 Qz2ef2 Qz81 Qz2f4c Qz5 Qz1fc6 Qz1e Qzc Qz63.
Import Qz2eff.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition creation_open_publications(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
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
returned_start a u ev rec ->returned_creation_open a u ev rec ->child_publication start a a u ev rec tail lower /\creation_address a u.

Theorem open_creation_handlers input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
creation_open_publications start lower ->creation_tail_publications start lower.
Proof.
intros D start U P Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
intros z Hit Exit Start.
exact(Use z Hit Exit Start(returned_open input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)).
Qed.
End Qz2f9e.

Module Qz2f9f.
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
Import BBCall Qz2075 BBCopy Qz2078 Qz2a12 Qz28f0 Qz1f4d Qz2f9e Qz2f46 Qz2f50 Qz206b Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz127b Qz23 Qz1bef Qzf46 Qzf Qz18 Qz1da Qz1374 Qz46f Qz2ac Qz5d5 Qz10 Qz2ef2 Qzf5e Qz81 Qz71b Qz2f4d Qz2f4c Qz5 Qz1fc6 Qz1e Qzc Qz63.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Theorem buffer_creation_handlers input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
creation_open_publications start lower.
Proof.
intros D start U P.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
intros z Hit Exit Start Open.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as Ma.
pose proof(resume_creation a u ev rec Ma Fr Gap Open)as Resume.
destruct(creation_publication_layout false None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)
as(_ & _ & Capture & Obs & (caller & V & Q & Fits & Fields) & Address & child & cr & msg & Act & C & Fc & G & L & Link & B).
split;[|exact Address].
refine(conj Obs(conj (popped_bank caller u ev rec tail root stack Nest (proj1(proj1 Q)) Fits (fun i InSlot=>Fields i ltac:(cbn in InSlot;intuition lia)))(conj Capture _))).
exists child,cr,(n2w 2),msg.
assert(NZ:(n2w 2:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link B))))))).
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Import Qz2f21 Qz2f23 Qz2f25 Qz250a Qz2f26 Qz1f22.
Import Qz2f00.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz1f3e BBCall Qz2075 Qz206a BBCopy Qz2078 Qz1959 Qzcb8 Qz1f4d Qz1fbc Qz1f0 Qz206b Qz21e5 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz1454 Qz1ef3 Qzf46 Qz8ad Qzf Qz1da Qz46f Qz19fb Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz1fcd Qz1f7 Qz60b Qz2d05 Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2ef0 Qz2f03 Qz2f0b Qz2f1a Qz2e92 Qz2e93 Qz2eb3 Qz63.
Import Qz2ac Qz18 Qz23 Qz5 Qz81 Qz2f1b Qz24b6 Qz1f51 Qz54 Qz188a Qzde.
Import Qz2f1c Qz24e7.
Import Qz2f1d Qz232f.
Import Qz2f01 Qz127b Qz2f20 Qz2ef3 Qz3d1 Qz1374 Qz1bef Qz450 Qz2008 Qz71b Qz2ef8 Qz186f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem publish_quiet_complete input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_lookup_handles start lower ->bb_aw_head start lower ->paid_publications start lower ->published_launches start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ refine(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ ev rec tail root stack Chain Ex Nest Pb).
unfold launch_bytes in I;cbn[List.In]in I|-*;intuition congruence. }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached Qz1e.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w(w2n op))) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(early_handler_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(warm_inv_anch input ctxt s0 k lower a u e e ev rec started_mark(function_body f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(early_handler_warm a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached Qz1e.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w(w2n op))) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(early_handler_room input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0 (Ix0 & Fits0) En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(warm_inv_fits _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0
(conj(proj1 Ix0)(proj1(proj2 Ix0))) En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(early_handler_warm a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
destruct(dispatch_room_success start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena WWcb WRcb Body)
as[Ok|(z & (en & mid & Reach & ReturnG & Quiet & Origin & Operand & Live & Fits & End) & Exit)].
- left;exact Ok.
- right.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(generic_publication_kind (w2n op) input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest
(proj1(proj1 Live))(proj2 Live) Fits
(proj2(proj1 Live))(or_introl Quiet) ReturnG (N.le_trans _ _ _ Low Time)
ltac:(rewrite Exit;exact End) ltac:(intuition congruence) Ex (fun _=>conj Quiet(conj Origin Operand)) ltac:(intro Contra;contradiction)).
Qed.
End Qz2fa0.

Module Qz2fa1.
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
Import Qz1cfc Qz224d Qz2215 Qz2218 Qz224a Qz24bf Qz24c0 Qz24c1 Qz24da Qz2212 Qz24e1 Qz24df Qz2276 Qz2206 Qz2249 Qz24e2 Qz24e4 Qz24e5 Qz2217 Qz20b3 Qz24d3 Qz24d5 Qz22eb Qz220e Qz1f47 Qz24d9 Qz105f Qz2f2 Qzd4 Qz3 Qz2b5 Qz1c1f Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qz127b Qz23 Qz319 Qz473 Qz1b51 Qze0 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qz6f5 Qz1377 Qze3 Qz5 Qz670 Qz12ab Qz1010 Qz1e.
Import SourceSemantics Parameters.
Import Qz24e6 Qz1aac Qz1be2 Qz1bef Qz189e Qz23 Qz1e.
Import Qz24e7 Qz24d6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Theorem destruct_target_dispatch input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
destruct_fields s ev rec ->placed_frame_buffer s ev ->gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros D start U P Site Fetch Run Time
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B & Loc & Init & Journal & Log & Apart) Pb.
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Site)as(block & Hb & Floor).
rewrite Bs in Hb;injection Hb as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(readable_destruct_read_words input ctxt s0 k frame_dispatch_call s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms (reached_root _ _) Fetch B Loc Floor Order Cut Init Journal)as Read.
refine(proj1(proj2(Read _ Run))).
clear Read.
rename Site into Sys,Ms into Mlocal,M into BootMap,Cut into Time0.
pose proof(reached_root frame_dispatch_call s)as Site.
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt s0 k frame_dispatch_call s h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P Mlocal Site Fetch Eq B Loc Floor Order Time0 Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(indexed_readable_destruct_deletion_input input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Mlocal Site Fetch B Loc Order Floor Time0 Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt s0 k frame_dispatch_call s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P Mlocal Site Fetch E B Loc Floor Order Time0 Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp2 & _ & _ & _ & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ Mlocal Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ Mlocal Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp2 site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
Qed.
End Qz2fa1.

Module Qz2fa2.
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
Import Qz133c Qz1cfc Qz8b1 Qz2f06 Qzf26 Qz12fe Qz248f.
Import Qz188a Qz1d05 Qz1a9 Qzde Qz127b Qz23 Qz1aac Qz1be2 Qz2f07 Qz2f04 Qz1bef Qz2f08 Qz18 Qz186f Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1d12 Qz1c5c Qz1e.
Import Qz21e2 Qz1d07 Qz1899 Qzd4 Qz54.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem account_target_dispatch input ctxt s0 k lower (a u:S) ev rec op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->(op=49 \/op=63 \/op=59) ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
account_head a ev rec ->gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op simple_ops)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(target_slot a ev rec Fr Gap St)as(_ & Hand & _).
pose proof(executing_stack_floor a ev rec St)as Floor0.
refine(simple_target_cell frame_dispatch_call a a u ev rec op _ Byte (reached_root _ _) Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t /\gas_cell t ev 112=gas_cell h ev 112).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Which as[->|[->| ->]].
- exact(account_tail_light input ctxt s0 k _ bal_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape (proj1 account_tails_checked) Site Bh U P Body Good ltac:(lia)).
- exact(account_tail_light input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape (proj2 account_tails_checked) Site Bh U P Body Good ltac:(lia)).
- pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct & Cc & Ka & Kc).
exact(ext_tail_light input ctxt s0 k _ size_charge size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D
op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia)). }
destruct Final as(((Stack & Obs) & Buf) & Slot).
destruct(target_slot t ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold gas_cell in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
now rewrite <-Slot.
Qed.
End Qz2fa2.

Module Qz2fa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz207d Qz207e BBCopy Qz1f4d Qz2499 Qz21e5 Qz21e4 Qz189e Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz31b Qz189a Qz2f07 Qz2f15 Qz24e7 Qz24b6 Qz2f09 Qz21e3 Qz232f Qz1ef3 Qzf46 Qzf Qz18 Qz1da Qz46f Qz2ac Qz5d5 Qz10 Qz81 Qz2f7a Qz5 Qz2f02 Qz1fc6 Qz1e Qzc Qz2332 Qz2f0a Qz2f0b Qz63.
Import Qz2f01 Qz2fa1 Qz21e2 Qz2f8f Qz2fa2 Qzd4 Qz1bef.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_light_targets input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
payment_light_writer a(w2n op) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->qbb a ev rec u /\
(~List.In(w2n op)log_bytes ->gas_cell u ev 112=gas_cell a ev 112).
Proof.
intros D start U P Warm (Self & Log & Destr & Transient & Storage & Writes & Core)
head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
intros ev rec Ex Pb Fr Gap Arena.
assert(Keep:(qbb a ev rec u /\gas_cell u ev 112=gas_cell a ev 112) ->
qbb a ev rec u /\(~List.In(w2n b)log_bytes ->gas_cell u ev 112=gas_cell a ev 112))
by(intros (Q & Ptr);split;[exact Q|intros;exact Ptr]).
destruct Light as[E|[E|[E|[E|[E|[Acc|[E|[(E & Buf)|(I & Buf)]]]]]]]].
- destruct(Self head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)
as(bs0 & pl & rows & n & bo & arr & tx0 & lg & builder & msg0 & fence0 & first0 & Ix & T).
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(proj1(selfbalance_target input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Fr Gap Ix T)). }
exact(selfbalance_light input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Pb Fr Gap Ix T).
- pose proof(Destr head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Fields.
unfold w2w in Fetch;rewrite E in Fetch.
split;[exact(light_destruct_dispatch input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb)|].
intros _;exact(destruct_target_dispatch input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb).
- pose proof(Transient head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Tab.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(transient_target input ctxt s0 k a u ev rec D Site Fetch Body Ex Fr Gap
(transient_table_bounds input ctxt s0 k a ev rec D Site Tab)). }
exact(transient_initialized input ctxt s0 k a u ev rec D Site Fetch Body Ex Pb Fr Gap
(transient_table_bounds input ctxt s0 k a ev rec D Site Tab)).
- pose proof(Storage head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Head.
pose proof(dispatch_cache_of_head input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Fr Head)as Cache.
pose proof(dispatch_cache_frames input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Cache)as Frames.
destruct Head as(bs0 & pl & rows & n & bo & arr & tx0 & lg & builder & msg0 & fence0 & first0 & aa & ak & Linked & _).
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(storage_load_target input ctxt s0 k a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 aa ak
D Site Fetch Body Ex Pb Fr Gap Linked Frames).
- assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW)
as(e & r & aa & ak & _ & _ & _ & (Act & _) & L).
pose proof Ex as((Act2 & _) & _).
unfold active_child in Act,Act2;rewrite Act2 in Act;injection Act as <-.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Cells.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(store_initialized_target input ctxt s0 k a u ev rec lower D Site Fetch Body Time Ex Pb Fr Gap
(store_sites_warm input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Ex Fr L Cells)).
- pose proof(account_dispatch_ready _ _ _ Warm (lookup_account_part _ _ _ Core) Acc
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap)as AccHead.
split.
2:{ intros _;exact(account_target_dispatch input ctxt s0 k lower a u ev rec (w2n b) D U P Site
ltac:(tauto) Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(light_account_dispatch input ctxt s0 k lower a u ev rec (w2n b) D U P Site Acc Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(extended_dispatch_ready [60;59] _ _ 59 Warm Core (or_intror(or_introl eq_refl))
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(account_target_dispatch input ctxt s0 k lower a u ev rec 59 D U P Site
(or_intror(or_intror eq_refl)) Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(light_size_dispatch input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(extended_dispatch_ready [60;59] _ _ 60 Warm Core (or_introl eq_refl)
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(light_copy_dispatch_target input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap Buf AccHead).
- destruct(Log _ I head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap Buf)as(l & Logs).
assert(Range:160<=w2n b<=164)by(destruct I as[H|[H|[H|[H|[H|[]]]]]];lia).
split;[|intros No;contradiction].
exact(light_log_dispatch _ a u ev rec l (w2n b) M Site Range Fetch (path_mapped _ _ _ _ M Site)
Fr Gap Ex Logs Pb Arena Buf Body).
Qed.

Lemma payment_light_watch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
payment_light_writer a(w2n op) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros D start U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena.
exact(proj1(payment_light_targets input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena)).
Qed.
End Qz2fa3.

Module Qz2fa4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz2ef1 Qz207e BBCopy Qz2069 Qz2f9f Qz2f9e Qz2f46 Qz450 Qz188a Qz1a9 Qz1b3 Qz1b4 Qz1ff7 Qz1b0 Qz23 Qz189a Qz18 Qz1da Qz1374 Qz46f Qz1b65 Qz2f2e Qz5d5 Qz5f7 Qz2fa0 Qze1 Qz31e Qz81 Qz234c Qz2460 Qz2f78 Qz2f7a Qz2fa3 Qze3 Qz5 Qz2f7e Qz1e Qz2f0a Qz2f0b Qz2f20 Qz2e9a Qz2eb3 Qz63.
Import Qz2f79 Qz3d1.
Import Qz1bef Qz2ef3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Lemma payment_launches input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->extended_lookup_core [60;59] start lower ->
selected_transfer_targets start lower ->all_creation103 start lower ->published_launches start lower.
Proof.
intros D start U P Head Core Paid Cr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(lookup_call_part _ _ (lookup_account_part _ _ _ Core))as Calls.
exact(publish_quiet_complete input ctxt s0 k lower D U P (priced_handles _ _ (core_handles _ _ Calls)) Head
(publish_paid_calls input ctxt s0 k lower D U P Calls Head (selected_transfer_legacy _ _ Paid)
(selected_transfer_funds _ _ M Paid)
(publish_creation_handlers input ctxt s0 k lower D U P Head Cr
(open_creation_handlers input ctxt s0 k lower D U P
(buffer_creation_handlers input ctxt s0 k lower D U P))))).
Qed.

Import Qz2f01 Qz1b9 Qzf46 Qz1fc6 Qzf Qzc Qz10 Qz46f Qz8c Qz127b Qzde Qz1f4d.

Definition payment_rejected (start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
guest_arenas(dec_clock x) ->List.In(w2n op)launch_bytes ->~payment_launch_at a u(w2n op) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.

Lemma payment_ready_reduce input ctxt s0 k head lower bs tx msg fence first Live:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->bb_aw_head start lower ->payment_light_sites start lower ->
published_launches start lower ->bb_disp_res4 start lower /\payment_rejected start lower ->payment_ready_effects start head lower bs tx msg fence first Live ->
payment_writer_effects start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Warm Sites Launch (Dispatch & Reject) Effects x y j Past On Run Next CutL CutR Cut W Bank Keys.
destruct(Effects x y j Past On Run Next CutL CutR Cut W Bank Keys)as(Pop & Disp).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad Here u Body End.
destruct(Disp NC pc b Pc Fetch No Writer Bad Here u Body End)as(Pass & Other).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[I _];contradiction).
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Arena:guest_arenas a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl
(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))ltac:(lia)). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qze3.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
pose proof(Dispatch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)as By.
split;[exact By|].
destruct(classic(payment_light_writer a(w2n b)))as[Light|Heavy];[specialize(Pass(or_introl Light))|].
2:{ destruct(Other Heavy By)as(New & Outside).
destruct(classic(List.In(w2n b)launch_bytes))as[I|Not];[|exact(Outside Not)].
specialize(Pass(or_intror I)).
pose proof Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 L)as(E & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
assert(Step:Qz1bef.qbb a ev rec u \/Qz2ef3.child_publication start a a u ev rec tail lower /\
payment_new_key a u bs tx msg fence first).
{ destruct(classic(payment_launch_at a u(w2n b)))as[Success|Not].
2:{ left;destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec(executing_stack_data x a ev rec eq_refl L)Buf Fr Gap). }
specialize(New Success);destruct Success as(_ & L44 & L42 & L41 & LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x))).
{ intros([Q|Q] & C);[|exact(NCp(conj Q C))].
apply Heavy;unfold payment_light_writer;do 7 right;left;exact(conj (eq_sym Q) C). }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain (executing_stack_data x a ev rec eq_refl L) Nest Buf)as Pub.
destruct Pub as[Keep|(Published & Kind)];[now left|right;split;[exact Published|]].
intros parent top fs child fresh m Ca Cu Link.
pose proof Link as(_ & _ & Tag & _).
destruct(proj1(Kind fresh (proj1(proj2 Cu))) Tag)as(Create & Address).
exact(payment_traced_key a u bs tx msg fence first Address (New Create)
parent top fs child fresh m Ca Cu Link). }
rewrite End;refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
exact(payment_publication_stack start a u lower bs tx msg fence first ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Step Pass
(payment_key_frame x a bs tx msg fence first eq_refl Keys)). }
pose proof(payment_light_watch input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light)as Watch.
subst y.
destruct Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl L)as Entry.
destruct(Watch ev rec Entry Buf Fr Gap Arena)as((Out & Obs) & _).
pose proof(proj1 Out)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
exact(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Et Ct Obs Pass
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
Qed.
End Qz2fa4.

Module Qz2fa5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qzd4 Qz3d1 Qz234c Qz1ebf Qz229a Qz3b9 Qzf2.
Open Scope N_scope.
Definition receipt_readable_target {F} bs tx msg fence first (s:state 64 F) ev :=
exists pm addr,gas_cell s ev 112=panSem.Word pm /\gas_cell s pm 32=panSem.Word addr /\
(separated_block_account_key bs addr \/created_key s bs tx msg fence first addr) /\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).

(* A CREATE address can also be the execution target of a nested
   DELEGATECALL or CALLCODE. In that case the message pointer changes,
   but the target word still names a key held by a suspended record. *)
Definition saved_target {F}(s:state 64 F) ev rec tail :=
(gas_cell s rec 16=panSem.Word(n2w 2) /\gas_cell s ev 112=gas_cell s rec 40) \/
exists (p:word 64) r m pm,List.In(p,r)tail /\gas_cell s r 16=panSem.Word(n2w 2) /\
gas_cell s r 40=panSem.Word m /\gas_cell s ev 112=panSem.Word pm /\
w2n ev+280<=w2n(pm+n2w 32)%w /\gas_cell s pm 32=gas_cell s m 32.

Lemma saved_target_readable {F}(s:state 64 F) bs tx msg fence first ev rec tail:
current_chain s ev rec tail ->payment_key_stack bs tx msg fence first s ->
saved_target s ev rec tail ->receipt_readable_target bs tx msg fence first s ev.
Proof.
intros C Keys [ (Tag & Pointer) | (p & r & m & pm & I & Tag & Slot & Pointer & Gap & Same) ].
- assert(M:exists m,gas_cell s rec 40=panSem.Word m).
{ destruct C as(_ & _ & Chain).
inversion Chain as[? ? Root|? ? parent prev kind m rest NZ Link More];subst.
- rewrite Root in Tag;discriminate Tag.
- exists m;exact(proj2(proj2(proj2 Link))). }
destruct M as(m & Slot).
destruct(Keys ev rec tail C ev rec (or_introl eq_refl) Tag m Slot)as(key & Addr & Gap & K).
exists m,key;exact(conj(eq_trans Pointer Slot)(conj Addr(conj(or_intror K)(or_intror Gap)))).
- destruct(Keys ev rec tail C p r (or_intror I) Tag m Slot)as(key & Addr & _ & K).
exists pm,key;exact(conj Pointer(conj(eq_trans Same Addr)(conj(or_intror K)(or_intror Gap)))).
Qed.
End Qz2fa5.

Module Qz2fa6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz3 Qz1 Qz2ee Qz188a Qz1889 Qz189b Qz1594 Qz1591 Qz1a9 Qz4a Qzde Qz473 Qz1582 Qz477 Qz18 Qz2c Qz10 Qz55 Qz1d07 Qz491 Qz5 Qzc Qz1895 Qz157e Qz157c Qze63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import SourceSemantics.

Definition slot_state {F}(origin x:state 64 F) ev rec:=executing_stack_state x ev rec /\gas_cell x ev 112=gas_cell origin ev 112.
Lemma slot_state_data {F}(origin x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->slot_state origin x ev rec ->slot_state origin y ev rec.
Proof.
intros D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
unfold gas_cell;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.

Lemma target_dispatch_run {F}(s t:state 64 F) ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->slot_state s z ev rec) ->
gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Fetch M Fr Gap St Call Action.
destruct(target_slot s ev rec Fr Gap St)as(Cls & Hand & Live).
set(a:=(ev+n2w 112)%w)in *;unfold gas_cell;fold a.
set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Lemma target_positions {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->executing_stack_state s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
executing_stack_state t ev rec /\gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros M Fr Gap I J Height Li Lj Live Run.
split;[exact(proj1(swap_positions_executing s t ev rec i j sp rv M Fr Gap I J Height Li Lj Live Run))|].
destruct Live as((Ev & R & Empty & Placed) & Bank & Record).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
assert(Flds:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Bound;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
apply Flds;lia.
Qed.
Theorem target_swap_body {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>executing_stack_state x ev rec /\gas_cell x ev 112=gas_cell s ev 112).
refine(swap_dispatch_invariant ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
unfold gas_cell;rewrite(f_equal fst D:memory y=memory x);exact K.
- intros x (S & _);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx (S & Words) E Good.
destruct S as(St & Bk & R);split;[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
(destruct(target_slot x ev rec Fx Gap (conj St(conj Bk R)))as(Cls & _ & _ & Apart & _);
exact(eq_trans(stack_phrase_kept stmt x y ev rec fuel rr _ Checked Mx Fx Gap (conj St(conj Bk R)) Apart Cls E Good) Words)).
- intros x y i j sp rv Mx Fx I J H Li Lj (S & W) E.
destruct(target_positions x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy & K).
exact(conj Sy(eq_trans K W)).
- exact(conj Live eq_refl).
Qed.

Lemma target_positioned_call {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
slot_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
slot_state origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(slot_state_data origin u (set_locals(locals s)u) ev rec eq_refl).
destruct Live as(L & W).
destruct(target_positions en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N & K).
exact(conj N(eq_trans K W)).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Theorem target_extended_swap {F} exchange(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->slot_state s z ev rec).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>slot_state s x ev rec) r Route Look eq_refl M
(fun x y=>slot_state_data s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:slot_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>slot_state s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>slot_state s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)];
first [exact(fun x (w:slot_state s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>slot_state_data s x y ev rec)
|exact(fun x y a b i j sp r=>target_positioned_call s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx ((St & Bk & R) & W) E Fw;split;
[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:(destruct(target_slot x ev rec Fx Gap (conj St(conj Bk R)))as(Cls & _ & _ & Apart & _);
exact(eq_trans(stack_phrase_kept stmt x y ev rec fuel rr _ Checked Mx Fx Gap (conj St(conj Bk R)) Apart Cls E Fw) W)). }
exact(target_dispatch_run s t ev rec _ Fetch M Fr Gap Live Call Action).
Qed.

Theorem target_swap {F}(s t:state 64 F)ev rec b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Range Fetch M Fr Gap Live Call.
apply(target_dispatch_run s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(target_swap_body b (dispatch_entry s(n2w b)) z ev rec r Range eq_refl M Fr Gap Live Run Good).
Qed.
End Qz2fa6.

Module Qz2fa7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz3 Qz17c Qz1 Qz757 Qz74e Qz1899 Qz188a Qz1889 Qz1a9 Qz4a Qzde Qz4f4 Qzf04 Qz4f6 Qzf07 Qz4f0 Qz74d Qz473 Qz7 Qz477 Qz18 Qz9d Qz2c Qzf05 Qz55 Qz1d07 Qz2fa6 Qz5 Qz1895 Qz4f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem target_push_suffix {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia]. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
destruct(target_slot u ev rec Fr Gap Lu)as(Cls & _ & _ & Apart & _).
pose proof(stack_phrase_kept immediate_push_end u z ev rec 2 r _ immediate_tail_checked Mu Fr Gap Lu Apart Cls Tail Flow)as Cells.
split.
- exact(proj1(executing_immediate_suffix s t ev rec hp nbytes r M Fr Low Gap Hp Hi Arg Size Live Run Good)).
- unfold gas_cell;rewrite(f_equal fst (eq_trans End Last):memory t=memory z), Cells.
rewrite Outside;[now rewrite Mem|right];change(w2n heap_limit)with scratchStart in Fit.
destruct Fr as(_ & HiEv & _);change(w2n ev+280<=2965299200)in HiEv.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma target_push_body {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size (Stack & Bank & Packet) Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
destruct(target_slot s ev rec Fr Gap (conj Stack(conj Bank Packet)))as(Cls & _ & _ & Apart & _).
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;split.
+ exact(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Good).
+ exact(stack_phrase_kept _ s u ev rec 1 _ _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) Apart Cls E Good).
- pose proof(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(stack_phrase_kept _ s u ev rec 1 _ _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) Apart Cls E Logic.I)as Before.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
destruct(target_push_suffix u t ev rec hp nbytes r (mapped_preserved _ _ _ _ E M) Fr Low Gap (eq_trans Ptr Hp) Hi A Size Lu Run Good)as(Next & After);split;[exact Next|].
exact(eq_trans After Before).
Qed.
Theorem target_push_dispatch {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
slot_state s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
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
destruct(target_push_body en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next & Keep).
split;[exact(executing_stack_data u t ev rec End Next)|unfold gas_cell;rewrite(f_equal fst End:memory t=memory u);exact Keep].
Qed.

Theorem target_push {F}(s t:state 64 F)ev rec hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Range Fetch M Fr Low Gap Hp Hi Live Call.
apply(target_dispatch_run s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(target_push_dispatch b (dispatch_entry s(n2w b)) z ev rec hp r Range eq_refl M Fr Low Gap Hp Hi Live Run Good).
Qed.
End Qz2fa7.

Module Qz2fa8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qz1afc Qz1b08 Qzd4 Qz3c9 Qz189e Qz189f Qz1a9 Qz4a Qz8b1 Qz1ae9 Qz1582 Qz1aff Qz18 Qz1374 Qz2c Qzf0a Qz15af Qz81 Qz5 Qz1e Qz1895 Qzf2e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.



Import Qz188a Qz1889 Qzde Qz1b3 Qz10 Qzc Qz2ee Qze63 Qz54 Qz1b0 Qze6a Qze6b Qz473.

Import Qz1d07 Qz2fa7 Qz2fa6 Qz1cfd Qz4f Qz22c5 Qz1fc5 Qz1899 Qz15ac.
Local Opaque opcode_effect_check stack_effect.

Theorem priced_target input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail (op:word 8) hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->executing_stack_state a ev rec ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(frame_dispatch_call,a)=(None,out) ->
bank_words a out ev rec /\gas_cell out ev 112=gas_cell a ev 112.
Proof.
intros D start Site Price Fetch M N Sx Hp Hi Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
assert(B:extended_bank_byte(w2n op)=true ->bank_words a out ev rec)
by(intro Test;exact(extended_bank_byte_frame a out ev rec hp _ Test Fetch M Fe Low Gap Hp Hi Sx Call)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[Jump|[ex E]]]]]]|Short].
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check|].
exact(target_checked_dispatch a out ev rec _ _ Check Fetch M Fe Gap Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push|].
exact(target_push a out ev rec hp _ Push Fetch M Fe Low Gap Hp Hi Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap|].
exact(target_swap a out ev rec _ Swap Fetch M Fe Gap Sx Call).
- exact(target_load_dispatch input ctxt s0 k a out root stack ev rec tail op D Site (or_introl LoadOp) Fetch M N Sx Call).
- exact(target_load_dispatch input ctxt s0 k a out root stack ev rec tail op D Site (or_intror Jump) Fetch M N Sx Call).
- split;[apply B;rewrite E;destruct ex;reflexivity|].
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite E in Fetch.
exact(target_extended_swap ex a out ev rec Fetch M Fe Gap Sx Call).
- split;[|exact(proj1(proj2(short_target_words a out ev rec op Short Fetch M Fe Gap Sx Call)))].
destruct Short as[E|(other & Active & Test)].
+ exact(early_bank a out ev rec op E Fetch M Fe Gap Sx Call).
+ unfold active_child in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(short_operand_dispatch_bank a out ev rec op M Fe Gap Sx Test Fetch Call).
Qed.
End Qz2fa8.

Module Qz2fa9.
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
Import Qz662 Qz673 Qz670 Qz229a Qzf0d Qz182e Qze99 Qzc08 Qz53c Qz159.
Open Scope N_scope.

Lemma owned_address_words (owns:word 64->N->Prop) key:
aligned 3 key ->owned_query 20 owns key ->
forall j,j=0 \/j=8 \/j=16 ->
exists b n,owns b n /\w2n b<=w2n key+j /\w2n key+j+8<=w2n b+n.
Proof.
intros Al (Size & Cover) j J.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
assert(Small:j<20)by lia.
destruct(Cover _ (ex_intro _ j(conj Small eq_refl)))as(b & n & O & Fit).
unfold contained_word in Fit;rewrite(query_cell_address key 20 j Size Small)in Fit.
exists b,n;split;[exact O|lia].
Qed.

(* Three aligned reads cover the full allocation, including the four
   padding bytes. The individual words may have different owners. *)
Lemma owned_created_key {F}(s:state 64 F)bs tx msg fence first owns key:
runtime_tables_owning s bs tx msg fence first owns ->
aligned 3 key ->w2n msg+176<=w2n key ->owned_query 20 owns key ->
created_key s bs tx msg fence first key.
Proof.
intros R Al Floor Cover.
destruct(owned_address_words owns key Al Cover 0 (or_introl eq_refl))as(b0 & n0 & O0 & L0 & H0).
destruct(owned_address_words owns key Al Cover 8 (or_intror(or_introl eq_refl)))as(b1 & n1 & O1 & L1 & H1).
destruct(owned_address_words owns key Al Cover 16 (or_intror(or_intror eq_refl)))as(b2 & n2 & O2 & L2 & H2).
split;[exact Al|split;[exact Floor|]].
exists(fun b len=>owns b len \/b=key /\len=24);split;[|right;auto].
apply(runtime_tables_extend s bs tx msg fence first owns (fun b len=>b=key /\len=24) R).
- intros hp old fresh warm P Bl Tx Wa G r I b n c k (-> & ->) Seg.
destruct(proj1 G r I)as((Base & _ & Wide & Contents) & Away).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c k Seg)as(_ & Size & _).
pose proof(Away b0 n0 c k O0 Seg)as A0.
pose proof(Away b1 n1 c k O1 Seg)as A1.
pose proof(Away b2 n2 c k O2 Seg)as A2.
clear -A0 A1 A2 L0 L1 L2 H0 H1 H2 Size;unfold segment_apart in *;lia.
- intros b len (-> & ->).
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds b0 n0 O0)as(B & _).
pose proof(Bounds b2 n2 O2)as(_ & _ & T).
split;[lia|split;[reflexivity|intros hp P]].
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;lia.
Qed.
End Qz2fa9.

Module Qz2faa.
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
Import Qz2fa9 Qz2fa5 Qz673 Qzf0d Qz1ebf Qzd4 Qzde Qz4a.
Open Scope N_scope.

Definition receipt_root_query {F}(head:state 64 F) msg owns:=
forall key,gas_cell head msg 32=panSem.Word key ->owned_query 20 owns key.

(* After the CREATE records and their inherited targets are handled, a
   message may still name the transaction target or a masked CALL operand.
   Neither case requires a fresh proof of table separation. *)
Definition receipt_target_origin {F}(head x:state 64 F) bs msg ev:=
exists pm key,gas_cell x ev 112=panSem.Word pm /\gas_cell x pm 32=panSem.Word key /\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w) /\
(separated_block_account_key bs key \/
gas_cell head msg 32=panSem.Word key /\aligned 3 key /\w2n msg+176<=w2n key).

Lemma receipt_origin_readable {F}(head x:state 64 F)bs tx msg fence first ev owns:
receipt_root_query head msg owns ->
runtime_tables_owning x bs tx msg fence first owns ->
receipt_target_origin head x bs msg ev ->
receipt_readable_target bs tx msg fence first x ev.
Proof.
intros Root R (pm & key & Link & Field & Place & Origin).
exists pm,key;refine(conj Link(conj Field(conj _ Place))).
destruct Origin as[Sep|(At & Al & Low)];[now left|right].
exact(owned_created_key x bs tx msg fence first owns key R Al Low (Root key At)).
Qed.

Lemma receipt_masked_origin {F}(head x:state 64 F)bs msg ev pm parent:
frame_record parent ->
gas_cell x ev 112=panSem.Word pm ->
gas_cell x pm 32=panSem.Word(parent+n2w 240)%w ->
w2n ev+280<=w2n(pm+n2w 32)%w ->
receipt_target_origin head x bs msg ev.
Proof.
intros(Low & High & _) Link Key Upper.
exists pm,(parent+n2w 240)%w;refine(conj Link(conj Key(conj(or_intror Upper)(or_introl _)))).
right;change(w2n parent+280<=2965299200)in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(2952790016<=w2n parent)in Low.
change(2952790016<=w2n parent+240 /\w2n parent+240+20<=18446744073709551616);lia.
Qed.
End Qz2faa.

Module Qz2fab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz2338 Qzd4 Qz1893 Qz188f Qz4a Qz1374 Qz234c Qz2fa5 Qz2faa Qz3ca Qz1375.
Open Scope N_scope.
Local Opaque evaluate.

Section Frames.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).

(* Each suspended caller may inherit its address only from a record
   that still exists when that caller resumes. *)
Definition target_frames (s:S) (frames:list(word 64*word 64)) :=
forall prefix p r rest,frames=List.app prefix ((p,r)::rest) ->
receipt_target_origin head s bs msg p \/ saved_target s p r rest.

Lemma target_frames_cons s p r rest:
target_frames s ((p,r)::rest) <->
(receipt_target_origin head s bs msg p \/ saved_target s p r rest) /\target_frames s rest.
Proof.
split.
- intro All;split;[exact(All nil p r rest eq_refl)|].
intros pre q u xs E;apply(All ((p,r)::pre));cbn;now rewrite <-E.
- intros(H & T) [|a pre] q u xs E;cbn in E.
+ injection E as <- <- <-;exact H.
+ injection E as _ E;exact(T pre q u xs E).
Qed.

Lemma target_frames_observed (s t:S) ev rec tail root stack tx fence first:
nested_frames root stack ((ev,rec)::tail) ->observed_equal s t ev rec ->
gas_cell t ev 112=gas_cell s ev 112 ->gas_cell t msg 32=gas_cell s msg 32 ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->payment_saved_key bs tx msg fence first s p r) ->
target_frames s ((ev,rec)::tail) ->target_frames t ((ev,rec)::tail).
Proof.
intros N Obs Active Root Keys Old pre p r rest E.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
assert(Keep:forall q u,List.In(q,u)((ev,rec)::tail) ->
forall i,List.In i link_offsets ->gas_cell t u i=gas_cell s u i)
by(intros q u I i W;exact(Obs _ (Links (q,u) I i W))).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a).
{ intros a A;apply Obs;split;[now right|intro Eq].
pose proof(nested_pair_gap _ _ _ N ev rec (or_introl eq_refl)).
rewrite Eq in A;rewrite frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Above:forall q u,List.In(q,u)((ev,rec)::tail) ->w2n ev<=w2n q).
{ intros q u [Eq|I];[injection Eq as <- <-;lia|].
pose proof(proj1(nested_records_above _ _ _ _ _ N q u I)).
pose proof(nested_pair_gap _ _ _ N q u (or_intror I));lia. }
assert(I:List.In(p,r)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now left).
pose proof(Above p r I)as Low.
assert(Field:gas_cell t p 112=gas_cell s p 112).
{ destruct I as[Eq|J];[injection Eq as <- <-;exact Active|].
destruct(nested_records_above _ _ _ _ _ N p r J)as(B & _ & Roof & _).
pose proof(nested_pair_gap _ _ _ N p r (or_intror J)).
change scratchEnd with 2965299200 in Roof.
apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old pre p r rest E)as[(pm & k & A & B & Place & Src)|[(Tag & Ptr)|(q & u & m & pm & J & Tag & Slot & Ptr & Gap & Same)]].
- left;exists pm,k;rewrite Field;refine(conj A(conj _ (conj Place Src))).
destruct Place as[->|G];[now rewrite Root|].
unfold gas_cell;rewrite High by lia;exact B.
- right;left;rewrite Field, (Keep p r I) by(cbn;tauto).
rewrite (Keep p r I 40) by(cbn;tauto);auto.
- assert(J0:List.In(q,u)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now right).
destruct(Keys q u J0 Tag m Slot)as(k & _ & Bound & _).
pose proof(Above q u J0).
right;right;exists q,u,m,pm.
rewrite Field, (Keep q u J0 16), (Keep q u J0 40) by(cbn;tauto).
refine(conj J(conj Tag(conj Slot(conj Ptr(conj Gap _))))).
unfold gas_cell;rewrite !High by lia;exact Same.
Qed.

Lemma target_inherit (s:S) ev rec tail child top cm pm:
target_frames s ((ev,rec)::tail) ->
gas_cell s child 112=panSem.Word cm ->
gas_cell s ev 112=panSem.Word pm ->
gas_cell s cm 32=gas_cell s pm 32 ->
w2n child+280<=w2n(cm+n2w 32)%w ->
target_frames s ((child,top)::(ev,rec)::tail).
Proof.
intros Frames Link Parent Copy High.
apply target_frames_cons;split;[|exact Frames].
destruct(proj1(proj1(target_frames_cons s ev rec tail) Frames))as
[(p & k & A & B & _ & Src)|[(Tag & Ptr)|(q & r & m & p & I & Tag & Slot & Ptr & _ & Same)]].
- rewrite Parent in A;injection A as <-.
left;exists cm,k;exact(conj Link(conj(eq_trans Copy B)(conj(or_intror High)Src))).
- right;right;exists ev,rec,pm,cm.
exact(conj(or_introl eq_refl)(conj Tag(conj(eq_trans(eq_sym Ptr)Parent)(conj Link(conj High Copy))))).
- rewrite Parent in Ptr;injection Ptr as <-.
right;right;exists q,r,m,cm.
exact(conj(or_intror I)(conj Tag(conj Slot(conj Link(conj High(eq_trans Copy Same)))))).
Qed.
End Frames.
End Qz2fab.

Module Qz2fac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qzd4 Qz1893 Qz3d1 Qz8b1 Qz1374 Qz234c Qz2fa5 Qz2fab Qz2faa Qz60b Qz3b9.
Open Scope N_scope.
Local Opaque evaluate.

Import alignment.

Section Stack.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).

Definition target_stack (s:S):=forall ev rec tail,current_chain s ev rec tail ->
target_frames head bs msg s ((ev,rec)::tail).

Lemma target_stack_seed:
root_structure head ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->
(exists key,gas_cell head msg 32=panSem.Word key /\aligned 3 key=true /\w2n msg+176<=w2n key) ->
target_stack head.
Proof.
intros(e & r & E & R & Tag) Pointer (key & Cell & A & Floor) ev rec tail (X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root head e r Tag))as Eq.
injection Eq as ->.
apply target_frames_cons;split.
- left;exists msg,key;exact(conj(Pointer e E)(conj Cell(conj(or_introl eq_refl)(or_intror(conj Cell(conj A Floor)))))).
- intros [|i pre] p q rest Bad;discriminate Bad.
Qed.

Lemma target_from_stack (s:S) ev rec tail:
target_stack s ->current_chain s ev rec tail ->~saved_target s ev rec tail ->
receipt_target_origin head s bs msg ev.
Proof.
intros Old Chain Miss.
destruct(proj1(proj1(target_frames_cons head bs msg s ev rec tail)(Old ev rec tail Chain)))as[Result|Bad];tauto.
Qed.

Lemma target_stack_intro (s:S) ev rec tail:
current_chain s ev rec tail ->target_frames head bs msg s ((ev,rec)::tail) ->target_stack s.
Proof.
intros (A & B & Chain) Good e r fs (E & R & Other).
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Other)as Eq;injection Eq as <-;exact Good.
Qed.

Lemma target_stack_move (s t:S) ev rec tail root stack tx fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
observed_equal s t ev rec ->gas_cell t ev 112=gas_cell s ev 112 ->
gas_cell t msg 32=gas_cell s msg 32 ->
payment_key_stack bs tx msg fence first s ->target_stack s ->
target_frames head bs msg t ((ev,rec)::tail).
Proof.
intros C N O A M Keys Old.
exact(target_frames_observed head bs msg s t ev rec tail root stack tx fence first N O A M
(Keys ev rec tail C)(Old ev rec tail C)).
Qed.

Lemma target_stack_pop (s t:S) child top ev rec tail root stack tx fence first:
current_chain s child top ((ev,rec)::tail) ->nested_frames root stack ((ev,rec)::tail) ->
current_chain t ev rec tail ->observed_equal s t ev rec ->
gas_cell t ev 112=gas_cell s ev 112 ->gas_cell t msg 32=gas_cell s msg 32 ->
payment_key_stack bs tx msg fence first s ->target_stack s ->target_stack t.
Proof.
intros C N Ct O A M Keys Old.
apply(target_stack_intro t ev rec tail Ct).
exact(target_frames_observed head bs msg s t ev rec tail root stack tx fence first N O A M
(fun p r I=>Keys child top _ C p r (or_intror I))
(proj2(proj1(target_frames_cons head bs msg s child top _)(Old child top _ C)))).
Qed.
End Stack.
End Qz2fac.

Module Qz2fad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz1b6d Qz2370 Qz2373 Qz2376 Qz245f Qz2421 Qz2352 Qz1f4d Qzd4 Qz1 Qz1893 Qz188f Qz4a Qz3d1 Qz8b1 Qz1374 Qz81 Qz234c Qz2fa5 Qz2fab Qz2faa Qz2fac Qz3b9 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate.

Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (head:S)(bs tx msg fence first:word 64).
Local Abbreviation T:=(target_stack head bs msg).
Local Abbreviation Keys:=(payment_key_stack bs tx msg fence first).









Lemma target_return (start s t:S) child top parent prev tail:
banked_buffer_head start s ->current_chain s child top ((parent,prev)::tail) ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->gas_cell t parent 112=gas_cell s parent 112 ->
gas_cell t msg 32=gas_cell s msg 32 ->Keys s ->T s ->T t.
Proof.
intros (ev & r & fs & root & stack & Ex & N & Spill & _) Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.

intros Act Cur Obs Ptr Cell Old Targets.
refine(target_stack_pop head bs msg s t child top parent prev tail root stack0 tx fence first Chain Sub _ Obs Ptr Cell Old Targets).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest & L);injection L as <- <- <-.
exact(transport_spill_links s t parent prev _ _ More (proj1(nested_link_cells _ _ _ _ _ Sub)) Obs).
Qed.

Lemma target_dispatch (start s t:S):
banked_buffer_head start s ->
(forall ev rec,active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\observed_equal s t ev rec /\gas_cell t ev 112=gas_cell s ev 112) ->
gas_cell t msg 32=gas_cell s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev & rec & tail & root & stack & ((Act & Cur & _) & _) & Nest & Ch & _) Same Cell Old Targets.
destruct(Same ev rec Act Cur)as(A & C & Obs & Ptr).
apply(target_stack_intro head bs msg t ev rec tail).
- exact(conj A(conj C(transport_spill_links s t ev rec _ _ Ch (proj1(nested_link_cells _ _ _ _ _ Nest)) Obs))).
- exact(target_stack_move head bs msg s t ev rec tail root stack tx fence first
(conj Act(conj Cur Ch)) Nest Obs Ptr Cell Old Targets).
Qed.
End Switch.
End Qz2fad.

Module Qz2fae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f4d Qzd4 Qz1899 Qz188a Qz1a9 Qz4a Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8b1 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2ac Qz10 Qz15af Qz1afa Qz81 Qz54 Qz55 Qz2461 Qz234c Qz2fa8 Qz2fac Qz2fad Qze3 Qzf0d Qz5 Qz1e Qzc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Import Qz8c Qz46f Qz1af9.

Definition target_path {F}(x y u:state 64 F) j pc:=
~cleanup_step(dec_clock x)y j /\
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
y=leave_dispatch(dec_clock x)u pc.

Section Driver.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(target_stack head bs msg).

Definition target_word_steps :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->T x ->
T y /\gas_cell y msg 32=gas_cell x msg 32.

Definition target_remaining :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->T x ->
(cleanup_step(dec_clock x)y j \/
(exists pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
target_path x y u j pc /\reached driver head frame_dispatch_call a /\
reached Qz1e.entry_call start frame_dispatch_call a /\
eval a frame_opcode_fetch=Some(ValWord(w2w op)) /\ ~priced_stack_at a op /\
evaluate(frame_dispatch_call,a)=(None,u) /\ state_frame y=state_frame u)) ->T y /\gas_cell y msg 32=gas_cell x msg 32.
End Driver.

Theorem target_iteration input ctxt s0 k head cut bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver head ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
target_remaining start head cut bs tx msg fence first Live ->
target_word_steps start head cut bs tx msg fence first Live.
Proof.
intros D start M At Heap Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(pc & u & byte & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as LocalBody.
pose proof(reached_iteration_dispatch _ head(dec_clock x)y j pc(proj1 Mi)LocalBody Run W NC Pc)as Here.
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(classic(priced_stack_at a byte))as[Test|No].
2:{ assert(Path:target_path x y u j pc).
{ split;[exact NC|split;[exact Pc|]].
destruct(normal_iteration_output (dec_clock x)y(proj1 Mi) Run)as[(mid & fin & Sel & Done & Fm & FinRun & ->)|(q & v & Q & E & Y)].
- exfalso;apply NC.
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';exact(conj Sel(conj Done(conj Fm(conj FinRun(conj J'(conj eq_refl(or_introl eq_refl))))))).
- rewrite Pc in Q;injection Q as <-;fold a in E;rewrite Call in E;injection E as <-;exact Y. }
apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj No(conj Call End)))). }
destruct(Heap x Lx)as(owns & hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & Msg & Bound & _).
pose proof Bank as(ev & rec & tail & root & stack & LiveX & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl LiveX)as Entry.
destruct(priced_target input ctxt s0 k a u root stack ev rec tail byte hp D Site Test Fetch Mi Nest Entry H Hi Call)
as((EndStack & Obs) & Ptr).
destruct(priced_dispatch_footprint a u ev rec hp byte Test Fetch Mi Fr (executing_stack_floor a ev rec Entry)
Gap (proj1 Entry) H Hi Call)as(_ & _ & Keep).
pose proof(f_equal (@memory 64 HostMemory.HostMemory) End:memory y=memory u)as Mem.
split;[|unfold gas_cell;rewrite Mem;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
refine(target_dispatch head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E & C & _).
unfold active_child in Ac,E;rewrite E in Ac;injection Ac as <-;rewrite C in Cur;injection Cur as <-.
pose proof(proj1(executing_stack_data u y ev rec (f_equal (@memory_globals _)End) EndStack))as(A & R & _).
refine(conj A(conj R(conj _ _))).
+ intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+ unfold gas_cell;rewrite Mem;exact Ptr.
- unfold gas_cell;rewrite Mem;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2fae.

Module Qz2faf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ab1 Qz1c5f Qz1c5e Qz1b6f Qz1af5 Qz1af8 Qz1aa2 Qz1b10 Qzd4 Qz17c Qz3c9 Qz189e Qz1899 Qz188a Qz1a9 Qz4a Qzde Qz152b Qz152c Qz1aad Qz1aff Qz18 Qz2c Qz2ac Qz81 Qz2464 Qz1d07 Qzf0d Qz5 Qz1e Qz1895 Qz8f2 Qz6ac Qzc49 Qz1b70 Qz1b71.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Import SourceSemantics.
Import ListNotations.
Import HostMemory.

Lemma low_target {F}(s:state 64 F) ev rec a:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n a+8<=scratchStart ->
kept_class ev rec a /\handler_outside ev rec a /\cellP s ev rec a(memory s a).
Proof.
intros Fr Gap L Small.
pose proof(executing_stack_floor s ev rec L)as Low.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(A:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Small|intros i I;apply A;cbn in I;lia]|split].
- split;[intros i I;apply A;cbn in I;lia|].
intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact L|split;[|reflexivity]].
intros bank c B C;destruct(proj2(proj2(proj2(proj1 L))))as(base & h & cap & fp & top & B' & _ & _ & _ & _ & Fit & _).
rewrite B in B';injection B' as <-;left;lia.
Qed.

Lemma target_read input ctxt s0 k s t ev rec (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->payment_read_byte op ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
runtime_tables_owning s bs tx msg fence first owns ->w2n(block_key_address bs)+64<=w2n tx ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\gas_cell t ev 112=gas_cell s ev 112 /\gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start M0 Site Fetch Byte Fr Gap Live
(hp & old & fresh & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & Bs & _) End Call.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
change(w2n hp<=scratchStart)in Max.
pose proof(executing_stack_floor s ev rec Live)as Small.
pose proof(proj1 Live)as Stack.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
set(addr:=(ev+n2w 112)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(target_slot s ev rec Fr Gap Live)as(Class & Hand & Cell).
set(key:=(msg+n2w 32)%w).
assert(Off:w2n key=w2n msg+32)by(unfold key;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
destruct(low_target s ev rec key Fr Gap Live ltac:(lia))as(Ck & Hk & Lk).
change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Byte as[Ar|[B64|B92]].
- destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(q & ws & B & W & Digits).
rewrite Bs in B;injection B as <-.
destruct Ar as[A|A].
+ assert(C:division_dispatch_check(w2w op)=true /\priced_arithmetic_byte(w2w op)=true).
{ change(division_dispatch_check(n2w(w2n op))=true /\priced_arithmetic_byte(n2w(w2n op))=true).
destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(arithmetic_frame_banks input ctxt s0 k s t ev rec _ D Site (proj2 C) Fetch M Fr Gap Live Call)|split].
* exact(arith_dispatch_cell input ctxt s0 k s t ev rec addr ws _ D Site (proj1 C) Fetch Fr Gap Class Hand W ltac:(lia) Cell Call).
* exact(arith_dispatch_cell input ctxt s0 k s t ev rec key ws _ D Site (proj1 C) Fetch Fr Gap Ck Hk W ltac:(lia) Lk Call).
+ destruct(arith2_byte_checks _ A)as(C & Pr).
split;[exact(arithmetic_frame_banks input ctxt s0 k s t ev rec _ D Site Pr Fetch M Fr Gap Live Call)|split].
* exact(arith_dispatch_cell2 input ctxt s0 k s t ev rec addr ws _ D Site C Fetch Fr Gap Class Hand W ltac:(lia) Cell Call).
* exact(arith_dispatch_cell2 input ctxt s0 k s t ev rec key ws _ D Site C Fetch Fr Gap Ck Hk W ltac:(lia) Lk Call).
- rewrite B64 in Fetch.
split;[exact(arithmetic_frame_banks input ctxt s0 k s t ev rec (n2w 64) D Site ltac:(vm_compute;reflexivity) Fetch M Fr Gap Live Call)|split].
+ exact(anc_dispatch_cell start s t ev rec addr bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Class Hand Bs ltac:(lia) ltac:(right;lia) Cell Call).
+ exact(anc_dispatch_cell start s t ev rec key bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Ck Hk Bs ltac:(lia) ltac:(right;lia) Lk Call).
- rewrite B92 in Fetch.
split;[exact(tload_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Call)|split].
+ exact(tload_dispatch_cell input ctxt s0 k s t ev rec addr D Site Fetch M Fr Gap Class Hand High Cell Call).
+ destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)ProofBatch0081.Qz1b71.tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia) ltac:(lia) Call)as(St1 & Keys & W).
apply(W key);[unfold tload_keep;lia|lia].
Qed.
End Qz2faf.

Module Qz2fb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f4d Qzd4 Qz1899 Qz188a Qz1a9 Qz4a Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8b1 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2ac Qz10 Qz15af Qz1afa Qz81 Qz54 Qz55 Qz2461 Qz234c Qz2fa8 Qz2fac Qz2fad Qze3 Qzf0d Qz5 Qz1e Qzc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Import Qz2fae Qz2faf Qz2464 Qz189e Qzde Qz23 Qz182f Qz8f2.
Section Driver.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Context (start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(target_stack head bs msg).

Definition target_filter (other:S->word 8->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->T x ->
(cleanup_step(dec_clock x)y j \/
(exists pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
target_path x y u j pc /\reached driver head frame_dispatch_call a /\
reached Qz1e.entry_call start frame_dispatch_call a /\
eval a frame_opcode_fetch=Some(ValWord(w2w op)) /\ other a op /\
evaluate(frame_dispatch_call,a)=(None,u) /\ state_frame y=state_frame u)) ->T y /\gas_cell y msg 32=gas_cell x msg 32.
End Driver.


Definition after_local_read {F}(a:state 64 F)(op:word 8):=
~priced_stack_at a op /\ ~payment_read_byte op.

Theorem target_read_steps input ctxt s0 k head cut bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->w2n(block_key_address bs)+64<=w2n tx ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
target_filter start head cut bs tx msg fence first Live after_local_read ->
target_word_steps start head cut bs tx msg fence first Live.
Proof.
intros D start At Bound Heap Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
refine(target_iteration input ctxt s0 k head cut bs tx msg fence first Live D M At Heap _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc & u & byte & Path & Here & Site & Fetch & No & Call & End)].
{ apply Rest;now left. }
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(classic(payment_read_byte byte))as[Test|Other].
2:{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj(conj No Other)(conj Call End)))). }
destruct(Heap x Lx)as(owns & Rt).
pose proof Bank as(ev & rec & tail & root & stack & LiveX & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl LiveX)as Entry.
destruct(target_read input ctxt s0 k a u ev rec byte bs tx msg fence first owns D M Site Fetch Test Fr Gap Entry (preserve_reservations_frame x a bs tx msg fence first eq_refl owns Rt) Bound Call)
as((EndStack & Obs) & Ptr & Msg).
pose proof(f_equal (@memory 64 HostMemory.HostMemory) End:memory y=memory u)as Mem.
split;[|unfold gas_cell;rewrite Mem;exact Msg].
refine(target_dispatch head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E & C & _).
unfold active_child in Ac,E;rewrite E in Ac;injection Ac as <-;rewrite C in Cur;injection Cur as <-.
pose proof(proj1(executing_stack_data u y ev rec (f_equal (@memory_globals _)End) EndStack))as(A & R & _).
refine(conj A(conj R(conj _ _))).
+ intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+ unfold gas_cell;rewrite Mem;exact Ptr.
- unfold gas_cell;rewrite Mem;exact Msg.
Qed.
End Qz2fb0.

Module Qz2fb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qzd4 Qz1893 Qz188f Qz3d1 Qz1bef Qz2ef3 Qz1374 Qz234c Qz2fab Qz2faa Qz2fac Qz3b9 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate.

Section Published.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (head:S)(bs tx msg fence first:word 64).

(* Only fields of the new child matter. All saved targets are transported
   together by the observation already used for the spill chain. *)
Definition child_address (t:S) ev child fresh :=
(gas_cell t fresh 16=panSem.Word(n2w 2) /\gas_cell t child 112=gas_cell t fresh 40) \/
exists cm,gas_cell t child 112=panSem.Word cm /\w2n child+280<=w2n(cm+n2w 32)%w /\
(gas_cell t cm 32=panSem.Word(ev+n2w 240)%w \/
exists pm,gas_cell t ev 112=panSem.Word pm /\gas_cell t cm 32=gas_cell t pm 32).

Lemma publication_targets (start a u:S) lower ev rec tail root stack:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
qbb a ev rec u \/ child_publication start a a u ev rec tail lower ->
gas_cell u ev 112=gas_cell a ev 112 ->gas_cell u msg 32=gas_cell a msg 32 ->
(forall child fresh,current_chain u child fresh ((ev,rec)::tail) ->child_address u ev child fresh) ->
payment_key_stack bs tx msg fence first a ->target_stack head bs msg a ->target_stack head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
assert(More:observed_equal a u ev rec ->target_frames head bs msg u ((ev,rec)::tail)).
{ intro Obs;exact(target_stack_move head bs msg a u ev rec tail root stack tx fence first C N Obs Ptr Root Keys Targets). }
destruct Cases as[((Out & Obs) & _)|(Obs & _ & _ & child & fresh & kind & m & Et & Ct & _ & _ & _ & NZ & Link & _)].
- pose proof(proj1 Out)as(E & R & _).
apply(target_stack_intro head bs msg u ev rec tail);[|exact(More Obs)].
exact(conj E(conj R(transport_spill_links a u ev rec _ _ (proj2(proj2 C)) Links Obs))).
- pose proof(transport_spill_links a u ev rec _ _ (proj2(proj2 C)) Links Obs)as Old.
assert(Next:current_chain u child fresh ((ev,rec)::tail))
by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
apply(target_stack_intro head bs msg u child fresh _ Next).
destruct(Address child fresh Next)as[Tag|(cm & Site & Gap & [Mask|(pm & Parent & Copy)])].
+ apply target_frames_cons;split;[right;now left|exact(More Obs)].
+ apply target_frames_cons;split;[left|exact(More Obs)].
exact(receipt_masked_origin head u bs msg child cm ev (proj1(proj1(nested_frame_geometry _ _ _ N))) Site Mask Gap).
+ exact(target_inherit head bs msg u ev rec tail child fresh cm pm (More Obs) Site Parent Copy Gap).
Qed.
End Published.
End Qz2fb1.

Module Qz2fb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qzd4 Qz1893 Qz188f Qz3d1 Qz1bef Qz2ef3 Qz1374 Qz234c Qz2fab Qz2faa Qz2fac Qz3b9 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1f3b Qz2338 Qz1 Qz2fa5 Qz4a Qz1a9 Qz86c Qz81 Qz5 Qz55 Qz2f00 Qz2eff Qz8b1 Qz2fb1 Qz1f4d.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition caller_arguments {F}(a en:state 64 F) ev :=
exists sender recipient,has_word en(strlit "caller")sender /\has_word en(strlit "to")recipient /\
(recipient=(ev+n2w 240)%w \/
exists pm,gas_cell a ev 112=panSem.Word pm /\gas_cell a pm 32=panSem.Word recipient).

Import Qzf0d Qz4f Qzde.
Lemma root_operand_safe (head:S) bs tx msg fence first ev:
(exists owns,runtime_tables_owning head bs tx msg fence first owns) ->
Qzde.frame_record ev ->operand_safe ev(msg+n2w 32)%w.
Proof.
intros (owns & hp & old & fresh & warm & _ & _ & Max & _ & _ & _ & Size & Room & _)
(Floor & Limit & _).
change(w2n heap_limit)with 2952790016 in Max.
change(scratchStart)with 2952790016 in Floor.
change(scratchEnd)with 2965299200 in Limit.
assert(Off:forall p:word 64,w2n p<=2965299200 ->forall i,i<=32 ->
w2n(p+n2w i)%w=w2n p+i).
{ intros p Hi i Le;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
split.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia.
- left;rewrite Off by lia;lia.
Qed.

Lemma published_call_address (head a u:S) bs tx msg fence first ev rec tail root stack child fresh op:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
observed_equal a u ev rec ->gas_cell u ev 112=gas_cell a ev 112 ->
gas_cell u msg 32=gas_cell a msg 32 ->payment_key_stack bs tx msg fence first a ->
target_stack head bs msg a ->active_child u child ->
published_call a u op ->(exists owns,runtime_tables_owning a bs tx msg fence first owns) ->child_address u ev child fresh.
Proof.
intros C N Obs Ptr Root Old Targets Active
(en & mid & ch & cm & At & Run & Exit & Act & Link & Above & Args & Supply) (owns & Rt).
unfold active_child in Act;rewrite Active in Act;injection Act as <-.
assert(Bound:forall pm,gas_cell a ev 112=panSem.Word pm ->pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
{ intros pm Parent;destruct(proj1(proj1(target_frames_cons head bs msg a ev rec tail)(Targets ev rec tail C)))as
[(q & key & Eq & _ & Place & _)|Saved].
- rewrite Parent in Eq;injection Eq as <-;exact Place.
- destruct(saved_target_readable a bs tx msg fence first ev rec tail C Old Saved)as(q & key & Eq & _ & _ & Place).
rewrite Parent in Eq;injection Eq as <-;exact Place. }
assert(Keep:forall z:S,observed_equal a z ev rec ->
forall pm,gas_cell a ev 112=panSem.Word pm ->
(gas_cell a ev 112=panSem.Word msg ->gas_cell z msg 32=gas_cell a msg 32) ->
gas_cell z pm 32=gas_cell a pm 32).
{ intros z Watch pm Parent Low.
destruct(Bound pm Parent)as[->|High];[exact(Low Parent)|].
apply Watch;split;[now right|intro Eq].
pose proof(nested_pair_gap _ _ _ N ev rec (or_introl eq_refl)).
rewrite Eq in High;rewrite frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia. }
pose proof(root_operand_safe a bs tx msg fence first ev (ex_intro _ owns Rt) (proj1(proj1(nested_frame_geometry _ _ _ N))))as Safe.
destruct(Supply ev rec (proj1 C)(proj1(proj2 C)))as(Watch & ParentSlot & Quiet & Paid).
assert(Actual:caller_arguments a en ev).
{ destruct(classic(op=244 \/op=250))as[Q|Other].
2:{ destruct(Paid Other)as(sender & recipient & Caller & To & Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|(pm & Parent & Read)];[now left|right].
exists pm;split;[exact Parent|apply Read].
destruct(Bound pm Parent)as[->|High];[exact Safe|].
split;[intro Eq|right;lia].
pose proof(proj1(proj1(nested_frame_geometry _ _ _ N)))as(_ & Limit & _).
change(w2n ev+280<=2965299200)in Limit.
rewrite Eq in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Quiet Q)as(Preserved & pm & Parent & sender & recipient & Caller & To & Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right].
exists pm;split;[exact Parent|].
rewrite <-(Keep en Watch pm Parent (fun _=>eq_trans(eq_sym(Preserved bs tx msg fence first owns Rt)) Root));exact Inherited. }
destruct Actual as(sender & recipient & Caller & To & Kind).
pose proof(proj2(Args sender recipient Caller To))as Field.
right;exists cm;refine(conj Link(conj Above _)).
destruct Kind as[->|(pm & Parent & Same)];[now left|right].
exists pm;split;[exact(eq_trans Ptr Parent)|].
symmetry;rewrite Field,<-Same.
exact(Keep u Obs pm Parent (fun _=>Root)).
Qed.

(* The opcode-specific CALL proof is required only for a non-creation tag.
   A tag-2 publication already carries both copies of the pointer. *)
Lemma publication_targets_kind (head start a u:S) bs tx msg fence first lower ev rec tail root stack op:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
qbb a ev rec u \/ child_publication start a a u ev rec tail lower /\publication_kind a u op ->
gas_cell u ev 112=gas_cell a ev 112 ->gas_cell u msg 32=gas_cell a msg 32 ->
(exists owns,runtime_tables_owning a bs tx msg fence first owns) ->
payment_key_stack bs tx msg fence first a ->target_stack head bs msg a ->target_stack head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
refine(publication_targets head bs tx msg fence first start a u lower ev rec tail root stack C N _ Ptr Root _ Keys Targets).
- destruct Cases as[LocalCase|(New & _)];auto.
- intros child fresh Next.
destruct Cases as[((Ex & Obs) & _)|(New & Kind)].
+ destruct Next as(A & B & Ch).
destruct(proj1 Ex)as(Act & Cur & _).
unfold active_child in Act;rewrite A in Act;injection Act as ->.
rewrite B in Cur;injection Cur as ->.
pose proof(transport_spill_links a u ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Old.
pose proof(chain_determined _ _ _ _ Old _ Ch)as E.
apply(f_equal (@List.length _))in E;cbn in E;lia.
+ specialize(Kind fresh (proj1(proj2 Next))).
destruct(classic(gas_cell u fresh 16=panSem.Word(n2w 2)))as[Tag|Other].
2:{ assert(NC:~(op=240 \/op=245))by(intro Cr;exact(Other(proj1(proj2 Kind)Cr))).
exact(published_call_address head a u bs tx msg fence first ev rec tail root stack child fresh op
C N (proj1 New) Ptr Root Keys Targets (proj1 Next) (proj2(proj2 Kind)NC) Address). }
destruct(proj1 Kind Tag)as(_ & ch & cr & m & key & Act & Cur & _ & Link & Slot & _).
destruct Next as(A & B & _);unfold active_child in Act.
rewrite A in Act;injection Act as <-.
rewrite B in Cur;injection Cur as <-.
left;exact(conj Tag(eq_trans Link(eq_sym Slot))).
Qed.
End Qz2fb2.

Module Qz2fb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20c4 Qzd4 Qz1b25 Qz450 Qz189e Qz1899 Qz188a Qz44f Qz1a9 Qz4a Qzde Qz127b Qz1be4 Qz2065 Qz18 Qz1bbe Qz1b11 Qz4b7 Qz1b1e Qz2ac Qz81 Qz2465 Qz1d07 Qzf0d Qz5 Qz1e Qz1bb6 Qz1b1c Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma target_memory input ctxt s0 k a u v ev rec bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
read_memory_code a v ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
runtime_tables_owning a bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
bank_words a u ev rec /\gas_cell u ev 112=gas_cell a ev 112 /\gas_cell u msg 32=gas_cell a msg 32.
Proof.
intros D start M Site Test Fetch Body Arena L Buf Fr Gap
(hp & old & fresh & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _) S.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(executing_stack_floor a ev rec L)as Lo.
pose proof(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site)as ReadyK.
split;[exact(proj1(payment_memory_bank input ctxt s0 k a u v ev rec D M Site Test Fetch Body Ma Arena L Buf Fr Gap))|split].
2:{ destruct(memory_read_interval input ctxt s0 k a u v ev rec hp D Site Test ReadyK Ma Arena L Buf Fetch Fr Lo Gap Ptr Max Body)
as(_ & _ & Keep).
apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(target_slot a ev rec Fr Gap L)as(C & H & P).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
set(x:=(ev+n2w 112)%w)in *.
assert(O:w2n x=w2n ev+112)by(unfold x;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n rec<=w2n x)by lia.
assert(N32:x<>(ev+n2w 32)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N40:x<>(ev+n2w 40)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia).
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- exact(keccak_dispatch_cell input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(copy_cells a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ exact(copy_dispatch_cell input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ exact(copy_dispatch_cell input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ exact(rdc_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+ exact(mcopy_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- exact(mload_dispatch_cell a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- refine(output_dispatch_cell input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 _ Buf Arena P Body).
intros i I;unfold outside_interval;cbn[five_out List.In]in I;lia.
- destruct(checked_store_fields a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ exact(wide_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+ exact(byte_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End Qz2fb3.

Module Qz2fb4.
Import Qz2fae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20c4 Qz182f Qzd4 Qz450 Qz189e Qz188a Qz44f Qz1a9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8b1 Qz127b Qz23 Qz189a Qz18 Qz1da Qz1374 Qz5d5 Qz5f7 Qz81 Qz54 Qz55 Qz2461 Qz2fb0 Qz2fb3 Qz2fac Qz2fad Qze3 Qzf0d Qz5 Qz1e Qz8f2 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A local handler need only preserve the observed bank and the two
   address words. Apply the same driver argument to each family. *)
Lemma target_drop input ctxt s0 k head cut bs tx msg fence first (Live:S->Prop)
(before after:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start cut ->
saved_pair_words Qz1e.entry_call start cut ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
(forall x a u ev rec op owns,Live x ->state_frame a=state_frame x ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->before a op ->~after a op ->
evaluate(frame_dispatch_call,a)=(None,u) ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
runtime_tables_owning a bs tx msg fence first owns ->
bank_words a u ev rec /\gas_cell u ev 112=gas_cell a ev 112 /\gas_cell u msg 32=gas_cell a msg 32) ->
target_filter start head cut bs tx msg fence first Live after ->
target_filter start head cut bs tx msg fence first Live before.
Proof.
intros D start At U P Heap Step Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc & u & byte & Path & Here & Site & Fetch & No & Call & End)].
{ apply Rest;now left. }
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(classic(after a byte))as[Test|Other].
{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj Test(conj Call End)))). }
destruct(Heap x Lx)as(owns & Rt).
pose proof Bank as(ev & rec & tail & root & stack & LiveX & Nest & _ & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl LiveX)as Entry.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:guest_arenas a)by exact(consumer_arenas start x frame_loop cut M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(Step x a u ev rec byte owns Lx eq_refl Site Fetch No Other Call Arena Entry Buf Fr Gap
(preserve_reservations_frame x a bs tx msg fence first eq_refl owns Rt))
as((EndStack & Obs) & Ptr & Msg).
pose proof(f_equal (@memory 64 HostMemory.HostMemory) End:memory y=memory u)as Mem.
split;[|unfold gas_cell;rewrite Mem;exact Msg].
refine(target_dispatch head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E & C & _).
unfold active_child in Ac,E;rewrite E in Ac;injection Ac as <-;rewrite C in Cur;injection Cur as <-.
pose proof(proj1(executing_stack_data u y ev rec (f_equal (@memory_globals _)End) EndStack))as(A & R & _).
refine(conj A(conj R(conj _ _))).
+ intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+ unfold gas_cell;rewrite Mem;exact Ptr.
- unfold gas_cell;rewrite Mem;exact Msg.
Qed.

Definition after_memory_read {F}(a:state 64 F)(op:word 8):=
after_local_read a op /\ ~read_memory_code a (w2n op).

Theorem target_memory_steps input ctxt s0 k head cut bs tx msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start cut ->
saved_pair_words Qz1e.entry_call start cut ->
w2n(block_key_address bs)+64<=w2n tx ->w2n sponge_frontier<=w2n bs ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
target_filter start head cut bs tx msg fence first Live after_memory_read ->
target_word_steps start head cut bs tx msg fence first Live.
Proof.
intros D start At U P Bound Low Heap Rest.
refine(target_read_steps input ctxt s0 k head cut bs tx msg fence first Live D At Bound Heap _).
refine(target_drop input ctxt s0 k head cut bs tx msg fence first Live after_local_read after_memory_read D At U P Heap _ Rest).
intros x a u ev rec op owns Lx Same Site Fetch Prev After Call Arena Entry Buf Fr Gap Rt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
refine(target_memory input ctxt s0 k a u (w2n op) ev rec bs tx msg fence first owns D M Site _ Fetch Call Arena Entry Buf Fr Gap Rt Low).
apply NNPP;intro Miss;apply After;exact(conj Prev Miss).
Qed.
End Qz2fb4.

Module Qz2fb5.
Import Qz2fae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz208f Qz2090 Qz44f Qz1b3 Qz1b0 Qz8b1 Qz1da Qz5d5 Qz81 Qz2461 Qz2f9d Qz2467 Qz2fb0 Qz2fb4 Qz2fac Qzf0d Qz5 Qz1e Qz8f2 Qz1bb6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Definition target_writer {F}(a:state 64 F)(op:word 8):=
after_local_read a op /\ List.In(w2n op)packet_writers.

Lemma target_memory_complete {F}(a:state 64 F)(op:word 8):
after_memory_read a op ->
(List.In(w2n op)packet_ranges ->copy_ready a /\forall ev, active_child a ev ->store_range_check(memory a)ev=true) ->
target_writer a op.
Proof.
intros (Prev & No) Ranges;split;[exact Prev|].
destruct Prev as(P & Other).
assert(N:~read_arithmetic op)by(intro Ar;apply Other;now left).
assert(B:w2n op<>64)by(intro H;apply Other;right;now left).
assert(T:w2n op<>92)by(intro H;apply Other;right;now right).
destruct(pending_read_byte a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C & St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold packet_ranges in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.

Theorem target_writer_steps input ctxt s0 k head lower bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start (lower+1) ->
saved_pair_words Qz1e.entry_call start (lower+1) ->
w2n(block_key_address bs)+64<=w2n tx ->w2n sponge_frontier<=w2n bs ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
payment_meter_origin head lower Live ->
target_filter start head (lower+1) bs tx msg fence first (payment_history Live head) target_writer ->
target_word_steps start head (lower+1) bs tx msg fence first (payment_history Live head).
Proof.
intros D start At U P Bound Low Heap Meter Rest.
refine(target_memory_steps input ctxt s0 k head (lower+1) bs tx msg fence first (payment_history Live head)
D At U P Bound Low (fun x H=>Heap x(proj1 H)) _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc & u & byte & Path & Here & Site & Fetch & No & Call & End)].
{ apply Rest;now left. }
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
apply Rest;right;exists pc,u,byte;split;[exact Path|];refine(conj Here(conj Site(conj Fetch(conj _ (conj Call End))))).
apply(target_memory_complete a byte No);intro Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(payment_dispatch_ranges start a x (evaluate_decls_functions _ guestAst s0 D) Site eq_refl
(Meter x Past On ltac:(lia) (proj2 Lx) a byte eq_refl Here Fetch (or_introl Range))).
Qed.
End Qz2fb5.

Module Qz2fb6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz207d Qz207c Qz207e BBCopy Qz1f4d Qzd4 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz127b Qz31b Qz1310 Qz189a Qzf46 Qzf Qz1da Qz46f Qz5d5 Qz10 Qz81 Qz2f7a Qz2f87 Qz5 Qz1fc6 Qz1e Qzc Qz2f0a Qz2f0b Qz2e95 Qz2e9a Qz2eb3 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_quiet_pointer input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=244 \/w2n op=250) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P AWH (_ & _ & _ & _ & _ & _ & Core)
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
pose proof(priced_handles _ _ (core_handles _ _ (lookup_call_part _ _ (lookup_account_part _ _ _ Core))))as B.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exact(quiet_call_pointer input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
Qed.
End Qz2fb6.

Module Qz2fb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz207e BBCopy Qz54 Qz1f4d Qzd4 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz31b Qz1310 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz46f Qz2ac Qz5d5 Qz10 Qz81 Qze3 Qz5 Qz1fc6 Qz1e Qzc Qz63.
Import Qz2f46 Qz2f48 Qz2f45 Qz2ef1 Qz2efd Qz2efe Qz2edc Qz1c2a Qz2508 Qz2f4c Qz2f4d Qz2f50 Qz2eb5 Qz1bef.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_creation_pointer input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->all_creation103 start lower ->
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).

pose proof(creation_handler_facts input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
refine(creation_dispatch_pointer input ctxt s0 k lower a u (w2n op) ev rec D U P Site Body Low Lop Fa Fr Gap Ex _).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler (reached_trans _ _ _ _ _ _ Site Handler) Ea)as((_ & Tail) & Context & Both).
split;[exact Context|].
intros(_ & h & last & w & mid & AtH & Ih & Final & Rlast & Sc & (Iw & Slot) & Call & End).
assert(Mem:memory e=memory a)by exact(f_equal (@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t ((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:gas_cell e ev 112=gas_cell a ev 112)by(unfold gas_cell;now rewrite Mem).
rewrite Ptr.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index & b & Rb & Fb).
assert(Row:forall anchor,receipt_contract_site a u anchor ->launch_for w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH (Rebase _ Ih) Sc Rlast Final)as Contract.
exact(normal_contract_for anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract (proj1(proj1 Ih)) Sc Rlast). }
assert(Start:returned_start_at true None a u ev rec).
{ exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Yes;exact(eq_trans Slot Ptr)|].
refine(conj (reached_trans _ _ _ _ _ _ Reach Sc)(conj (Rebase _ Iw)(conj (proj2(Tail h AtH) w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(returned_open_at true None input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(resume_creation_at true None a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(creation_publication_layout true None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)eq_refl).
Qed.
End Qz2fb7.

Module Qz2fb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz133c Qzd4 Qz3 Qz1d10 Qz1eef Qz1899 Qz188a Qz44f Qz1a9 Qz4a Qzde Qz8b1 Qz127b Qz23 Qz1aac Qz1aad Qz1c2b Qz2307 Qz18 Qz186f Qz2ac Qz81 Qz1ef4 Qz21e2 Qze3 Qz5 Qz1e Qz8f2 Qz6ac Qz2306 Qz54 Qz2332.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem store_dispatch_word input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n msg<=w2n watch ->w2n watch+8<=scratchStart ->store_memory lower s ev rec ->
(forall h,reached frame_dispatch_call s (function_body guestFn_op_sstore) h ->state_frame h=state_frame s ->
store_table_word s h ev rec lower watch) ->
memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap (e & rr & aa & ak & _ & _ & _ & (E0 & _) & L) Low Below Memory Extra.
pose proof St as((A0 & _) & _).
unfold active_child in E0,A0;rewrite A0 in E0;injection E0 as <-.
pose proof(store_sites_warm input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
destruct(below_slot s ev rec _ Fr Gap St Below)as(_ & Hand & _).
refine(routed_target_cell frame_dispatch_call s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:store_field s ev rec watch h).
{ split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).
destruct(store_light_word s h z ev rec kb bs lower r watch (or_intror Below)
ltac:(lia) ltac:(lia) (Extra h At E) Mh Fr Gap K ltac:(lia) ltac:(lia) All (Frames h At E) Live Body Flow ltac:(lia))
as(((Stack & Obs) & Bz) & Slot).
exact(below_cell z ev rec _ _ Below Stack Slot).
Qed.

Theorem store_dispatch_recipient input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n bs ->store_memory lower s ev rec ->store_recipient_calls lower s ev rec msg ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap (e & rr & aa & ak & _ & _ & _ & (E0 & _) & L) Sponge Memory Cells.
pose proof St as((A0 & _) & _).
unfold active_child in E0,A0;rewrite A0 in E0;injection E0 as <-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(receipt_root_low s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
pose proof(store_recipient_frames input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Cells)as Extra.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Size & First & _).
refine(store_dispatch_word input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first (msg+n2w 32)%w
D Site Fetch Run Time St Buf Fr Gap _ _ Below Memory Extra).
- exists ev,rec,aa,ak. split;[exact Fr|].
split;[exact(executing_stack_floor s ev rec St)|].
exact(conj Gap(conj (proj1 St)L)).
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import Qzf21 Qz22fe Qz1981 Qz1377 Qz670.

Theorem store_dispatch_packets input ctxt s0 k (s t:S) ev rec tail lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->store_memory lower s ev rec ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall watch,contained_word base len watch ->store_packet_calls lower s ev rec watch ->
memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap L (X & Rt & All) Memory p r In base len Seg watch Cell Calls.
destruct(All p r In base len Seg)as(Own & Floor).
assert(Pw:packet_word s bs tx msg fence first watch)by(exists X,base,len;exact(conj Rt(conj Own(conj Floor Cell)))).
refine(store_dispatch_word input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first watch
D Site Fetch Run Time St Buf Fr Gap _ _ _ Memory
(store_packet_frames input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch
D Site St Fr L Pw Calls)).
- exists ev,rec,a,b. split;[exact Fr|].
split;[exact(executing_stack_floor s ev rec St)|exact(conj Gap(conj (proj1 St)L))].
- unfold contained_word in Cell;lia.
- destruct Rt as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold contained_word in Cell;lia.
Qed.
End Qz2fb8.

Module Qz2fb9.
Import Qz24b3.
Import Qz2337.
Import Qz248c Qz2478 Qz24b5 Qz1377 Qz1981.
Import Qz2487 Qz24b8 Qz24bc Qz234d.
Import Qz22e7.
Import Qz24f6 Qz2f62.
Import Qz2f81.
Import Qz2f83.
Import Qz2f89.
Import Qz1ef4.
Import Qz2f8c Qz2f8b Qz2f88 Qz2f87 Qz2e95 Qz207c.
Import Qz21e2 Qz2f8f Qz2499.
Import Qz24b7 Qz182f Qz2ac.
Import Qz1f3b Qzf0d Qz4a Qz4f Qz55 Qz86c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz2f01 Qz207e Qz206a BBCopy Qz1f4d Qzd4 Qz2f90 Qz450 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1ff7 Qz1b0 Qz3d1 Qz8b1 Qz23 Qz189a Qz1bef Qzf46 Qzf Qz18 Qz1da Qz1374 Qz1b65 Qz5d5 Qz5f7 Qz10 Qze1 Qz31e Qz81 Qz54 Qz2f9c Qz2f9d Qz234c Qz2460 Qz2f79 Qz2467 Qz2fa4 Qz2f7a Qz2fa3 Qz2fa5 Qz2fb0 Qz2fab Qz2fae Qz2faa Qz2fac Qz2fad Qz2fb2 Qz2fb5 Qze3 Qz5 Qz1e Qzc Qz2f20 Qz63.
Import Qz2fb6 Qz2f80 Qz2f7e Qz2fb7 Qz2ef1 Qz1ef4 Qz2f8f Qz1e6f Qze97 Qzd52 Qz44f.
Import Qz24b1 Qz249b Qz22eb Qz2498 Qz2334 Qz2fb8 Qz2332 Qz246a Qz2f15 Qz2f0c Qz133c Qz248f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma stack_same_frame (head x y:S) bs msg:
state_frame y=state_frame x ->target_stack head bs msg x ->target_stack head bs msg y.
Proof.
intros Frame Keep ev rec tail (A & B & Ch).
pose proof(f_equal (@memory _ _)Frame:memory y=memory x)as Mem.
rewrite(f_equal (@globals _ _)Frame:globals y=globals x)in A,B.
pose proof(spill_chain_memory y x _ _ _ (eq_sym Mem) Ch)as Sp.
specialize(Keep ev rec tail (conj A(conj B Sp))).
unfold target_frames,receipt_target_origin,saved_target,gas_cell;now rewrite Mem.
Qed.

Section Duties.
Context {F:Type}(start head:state 64 F)(cut:N)(bs tx msg fence first:word 64)(Live:state 64 F->Prop).

Definition target_edges rp rs rn ro ra rl rg :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
target_path x y u j pc ->reached driver head frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->target_writer a op ->
evaluate(frame_dispatch_call,a)=(None,u) ->
forall ev rec tail,current_chain x ev rec tail ->
(w2n op=85 ->store_source a bs rp rs rn ro ra tx rl rg msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail)) /\
(reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->high_cache_gap a msg ((ev,rec)::tail)))).
End Duties.

Definition receipt_journal {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a /\
live_lookup_core a /\caller_table_links a /\creation_journal_names a log.

Theorem target_edges_steps input ctxt s0 k head cut bs tx msg fence first Live rp rs rn ro ra rl rg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1e.entry_call start(cut+1) ->
saved_pair_words Qz1e.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1e.entry_call start driver head ->bb_aw_head start(cut+1) ->payment_light_sites start(cut+1) ->
selected_transfer_targets start(cut+1) ->all_creation103 start(cut+1) ->published_launches start(cut+1) ->payment_rejected start(cut+1) ->
payment_meter_origin head cut Live ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->Live x ->forall a,state_frame a=state_frame x ->receipt_journal a bs rp rs rn ro ra tx rl rg msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
target_edges start head (cut+1) bs tx msg fence first (payment_history Live head) rp rs rn ro ra rl rg ->
load_packet_site start head (cut+1) bs rp rs rn ro ra tx rl rg msg fence first
(fun x=>payment_history Live head x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) ->
receipt_packet_steps start head (cut+1) bs tx msg fence first Live
(fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) ->
target_filter start head (cut+1) bs tx msg fence first (payment_history (packet_live Live start bs tx msg fence first) head) target_writer.
Proof.
intros D start Layout U P Res At Warm Sites Paid CreateFacts Launch Reject Meter RootAt Heap Edges LoadAt Steps
x y j Past On Run Next ((Hx & Full & Stack & Own & Order) & Hpx) ((Hy & _) & Hpy) Cut W Bank Keys Targets Cases.
assert(Lx:payment_history Live head x)by exact(conj Hx(packet_history_forget Live start bs tx msg fence first head x Hpx)).
assert(Ly:payment_history Live head y)by exact(conj Hy(packet_history_forget Live start bs tx msg fence first head y Hpy)).
pose proof(Edges x y j Past On Run Next Lx Ly Cut W Bank Keys Targets)as Disp.
destruct Cases as[Step|(pc & u & b & Path & Here & Site & Fetch & WriterTest & Body & Frame)].
{ destruct(cleanup_parent_target input ctxt s0 k cut head x y j D Layout U P Res At Past On Run Next Cut W Bank Step)
as(child & rec & parent & prev & rest & Chain & Active & Cur & Obs & Ptr).
split;[|exact(proj1(proj1(Steps x y j Past On Run Next Hx (proj2 Lx) Hy Cut W (conj Keys Targets) Bank Full Stack Own Order) Step))].
exact(target_return head bs tx msg fence first start x y child rec parent prev rest Bank Chain Active Cur
Obs Ptr (proj1(proj1(Steps x y j Past On Run Next Hx (proj2 Lx) Hy Cut W (conj Keys Targets) Bank Full Stack Own Order) Step)) Keys Targets). }
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof Path as(NC & Pc & End).
pose proof WriterTest as((No & _ ) & Writer).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[I _];contradiction).
set(lower:=cut+1)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Arena:guest_arenas a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl
(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))ltac:(lia)). }
pose proof Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 L)as(E & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
pose proof(Disp pc u b Path Here Fetch WriterTest Body ev rec tail Chain)as StoreCalls.
pose proof(Stack ev rec tail Chain ev rec (or_introl eq_refl))as Packet.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl L)as Entry.
assert(TimeX:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk;unfold lower in *;lia).
destruct(RootAt x Past On TimeX (proj1 Lx) a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x (proj1 Lx))as(owns & RuntimeAtX & RootQuery).
assert(Watch:payment_light_writer a(w2n b) ->
qbb a ev rec u /\(~List.In(w2n b)log_bytes ->gas_cell u ev 112=gas_cell a ev 112)).
{ intro Light;exact(payment_light_targets input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Entry Buf Fr Gap Arena). }
assert(Classify:payment_light_writer a(w2n b) \/(~payment_light_writer a(w2n b) /\List.In(w2n b)launch_bytes)).
{ destruct(classic(payment_light_writer a(w2n b)))as[Light|Heavy];[now left|right;split;[exact Heavy|]].
destruct(classic(List.In(w2n b)launch_bytes))as[I|Not];[exact I|].
destruct(heavy_writer_range a _ Writer Heavy Not)as(Range & Bad).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exfalso;apply Bad;apply(proj1(payment_dispatch_ranges start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in *;lia)(proj2 Lx)a b eq_refl Here Fetch (or_intror Range)))). }
assert(Fields:gas_cell u ev 112=gas_cell x ev 112 /\gas_cell u msg 32=gas_cell x msg 32).
{ destruct(classic(List.In(w2n b)log_bytes))as[InLog|Outside].
2:{ destruct(classic(w2n b=71))as[Self|NotSelf].
{ destruct(proj1 Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Self ev rec Entry Fr Gap)
as(bs0 & pl & rows & n & bo & arr & tx0 & lg & builder & msg0 & fence0 & first0 & Ix & T).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 71)))by(rewrite Fetch;unfold w2w;now rewrite Self).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
destruct(selfbalance_target input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fa Body Time Entry Fr Gap Ix T)as(Pointer & Field).
refine(conj Pointer(Field msg _));exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR). }
split.
2:{ destruct(classic(w2n b=93))as[Store|OtherStore].
2:{ destruct(N.eq_dec (w2n b) 60)as[CopyOp|OtherCopy].
{ assert(Copy:copy_ready a).
{ exact(proj1(payment_dispatch_ranges start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in *;lia)(proj2 Lx)a b eq_refl Here Fetch (or_intror(or_introl CopyOp))))). }
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 60)))by(rewrite Fetch;unfold w2w;now rewrite CopyOp).
exact(copy_recipient_dispatch input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Copy Fa Body ltac:(rewrite End in Cut;exact Cut) Entry Buf Fr Gap ActWarm IxLive FloorR). }
destruct(N.eq_dec (w2n b) 84)as[LoadOp|OtherLoad].
{ assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 84)))by(rewrite Fetch;unfold w2w;now rewrite LoadOp).
destruct(packet_owner_reserved start x bs tx msg fence first Full Stack Own)as(Resv & _).
assert(Ra:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Resv ev rec tail Chain)as(reg & Rt & All).
exists reg;split;[exact(preserve_reservations_frame x a bs tx msg fence first eq_refl reg Rt)|exact All]. }
destruct(LoadAt x Past On TimeX (conj Lx(conj Keys Targets)) a u eq_refl Site Fa Body
ltac:(rewrite End in Cut;exact Cut) ev rec tail Chain Ra)as(Cache & _).
pose proof ActWarm as(e & r & aa & ak & _ & _ & _ & Link).
pose proof(proj1(proj1 Link))as Event;unfold active_child in Event.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e))in Event.
rewrite E in Event;injection Event as <-.
destruct(receipt_load_from_owner input ctxt s0 k a ev rec bs rp rs rn ro ra tx rl rg msg fence first aa ak
D Site (proj2 Link) Cache)as(Head & CacheGap).
exact(sload_cache_recipient input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body Entry Buf Fr Gap ActWarm FloorR U P ltac:(rewrite End in Cut;exact Cut) Head CacheGap). }
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(receipt_origin_readable head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(target_from_stack head bs msg x ev rec tail Targets Chain Missing). }
pose proof(active_warm_frame bs rp rs rn ro ra tx rl rg msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs rp rs rn ro ra tx rl rg msg fence first Ax Entry)
as(_ & Links & W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k a bs rp rs rn ro ra tx rl rg msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
destruct(N.eq_dec (w2n b) 85)as[WriteOp|OtherWrite].
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(dispatch_store_duties input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
FloorR LeftJ RightJ
(store_driver_from_source input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive CallerLinks
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
Jname ltac:(rewrite Body;rewrite End in Cut;exact Cut) (proj1(StoreCalls WriteOp))))as Duties.
exact(store_dispatch_recipient input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body ltac:(rewrite End in Cut;exact Cut) Entry Buf Fr Gap ActWarm FloorR Cells
(store_calls_from_layout input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (handler_table_duties input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (path_mapped _ _ _ _ M Site) (ordinary_store_duties start lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail)) Duties)))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|NotQuiet].
{ assert(TimeU:lower<=clock u)by(rewrite End in Cut;exact Cut).
pose proof(quiet_external_recipient input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2)as External.
pose proof(quiet_priced_recipient input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 External)as Priced.
pose proof(quiet_setup_recipient input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 Priced)as Setup.
refine(quiet_launch_word msg 32 input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 _).
right;refine(conj eq_refl(conj eq_refl(conj _(conj _ Setup)))).
- exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR).
- exists owns;exact(preserve_reservations_frame x a bs tx msg fence first eq_refl owns RuntimeAtX). }
destruct(classic(w2n b=241 \/w2n b=242))as[ValueCall|OtherPaid].
{ refine(payment_paid_word input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Buf Fr Gap Arena msg 32 _).
assert(Root:receipt_root a msg)by(exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR)).
assert(Success:paid_success_duties a (w2n b) ev lower msg).
{ refine(receipt_sender_fields input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) Jname _).
intros h AtH En pre Prefix Time.
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch
ValueCall ev rec Entry Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Prefix Time))). }
assert(Writers:paid_account_duties a (w2n b) ev rec msg).
{ intros h AtH En.
exact(paid_account_words input ctxt s0 k lower a u h (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site AtH Body ltac:(rewrite End in Cut;exact Cut) ValueCall
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH)) En Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(readable_target_frame bs tx msg fence first x a ev eq_refl Target)). }
right;refine(conj eq_refl(conj Root(conj _ Success))).
exact(paid_recipient_setup input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) Root
(paid_warm_duties input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2
(paid_priced_duties input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2
(paid_external_duties input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Writers)))). }
destruct(N.eq_dec (w2n b) 255)as[Suicide|OtherByte].
{ pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Suicide ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Suicide).
assert(Floors:destruct_floors a ev msg).
{ destruct Fields255 as(rt & stk & rest & l & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & c & d & Bal & _).
exact(packet_destruct_bounds x a ev msg rec eq_refl Packet
(proj1(proj1(proj2(proj1(proj1(proj2 Bal))))))). }
exact(destruct_root_recipient input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Fa Body ltac:(rewrite End in Cut;exact Cut) CallLayout Links
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) Jname Fields255 Floors). }
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|OtherAcc].
2:{ assert(Creation:w2n b=240 \/w2n b=245).
{ clear - Classify OtherByte OtherAcc OtherPaid NotQuiet Outside NotSelf OtherStore OtherCopy OtherLoad OtherWrite.
unfold payment_light_writer,launch_bytes in Classify;cbn[List.In]in Classify;intuition congruence. }
exact(payment_creation_recipient input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Creation ev rec Entry Buf Fr Gap Arena
bs rp rs rn ro ra tx rl rg msg fence first ActWarm (proj1(proj2(proj2 CallLayout)))
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) Links Jname FloorR). }
exact(recipient_dispatch input ctxt s0 k lower a u ev rec (w2n b) bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Acc Fetch Body ltac:(rewrite End in Cut;exact Cut) Entry Buf Fr Gap ActWarm IxLive FloorR). }
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 93)))by(rewrite Fetch;unfold w2w;now rewrite Store).
exact(transient_observe input ctxt s0 k a u ev rec bs rp rs rn ro ra tx rl rg msg fence first (msg+n2w 32)%w
D Site Fa Body Entry Fr Gap Tables LeftJ RightJ Jname Jcap (or_intror eq_refl)). }
destruct Classify as[Light|(_ & LaunchOp)];[exact(proj2(Watch Light)Outside)|].
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
- exact(payment_quiet_pointer input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Quiet ev rec Entry Buf Fr Gap Arena).
- destruct(classic(w2n b=241 \/w2n b=242))as[Two|Rest].
+ exact(payment_paid_word input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Two ev rec Entry Buf Fr Gap Arena ev 112 (or_introl(conj eq_refl eq_refl))).
+ refine(payment_creation_pointer input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch _ ev rec Entry Buf Fr Gap Arena).
unfold launch_bytes in LaunchOp;cbn[List.In]in LaunchOp|-*;intuition congruence. }
assert(Copy:copy_ready a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(proj1(payment_dispatch_ranges start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in *;lia)(proj2 Lx)a b eq_refl Here Fetch (or_intror(or_intror InLog))))). }
pose proof(proj1(proj2 Sites))as Log.
destruct(Log _ InLog head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Entry Fr Gap Copy)as(l & Logs).
assert(Range:160<=w2n b<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
destruct(log_target_cells start a u ev rec l (w2n b) bs tx msg fence first owns M Site Range Fetch
(path_mapped _ _ _ _ M Site) Fr Gap Entry Logs Buf Arena Copy Body
(preserve_reservations_frame x a bs tx msg fence first eq_refl owns RuntimeAtX))as(Pointer & Field).
exact(conj Pointer(Field(packet_log_target x a ev msg rec l eq_refl Packet Logs))). }
destruct Fields as(Ptr & Msg).
split;[|unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory y=memory u);exact Msg].
apply(stack_same_frame head u y bs msg Frame).
assert(LocalMove:qbb a ev rec u ->target_stack head bs msg u).
{ intros((Out & Obs) & _).
refine(target_dispatch head bs tx msg fence first start x u Bank _ Msg Keys Targets).
intros p r Ap Cr;unfold active_child in Ap,E;rewrite E in Ap;injection Ap as <-.
rewrite Cur in Cr;injection Cr as <-;pose proof(proj1 Out)as(Et & Rt & _).
exact(conj Et(conj Rt(conj Obs Ptr))). }
destruct Classify as[Light|(Heavy & I)];[exact(LocalMove(proj1(Watch Light)))|].
destruct(classic(payment_launch_at a u(w2n b)))as[Success|Not].
2:{ apply LocalMove;exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec Entry Buf Fr Gap). }
refine(publication_targets_kind head start a u bs tx msg fence first lower ev rec tail root stack (w2n b)
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest _ Ptr Msg _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)(stack_same_frame head x a bs msg eq_refl Targets)).
2:{ exact(ex_intro _ owns (preserve_reservations_frame x a bs tx msg fence first eq_refl owns RuntimeAtX)). }
destruct Success as(_ & L44 & L42 & L41 & LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x))).
{ intros([Q|Q] & C);[|exact(NCp(conj Q C))].
apply Heavy;unfold payment_light_writer;do 7 right;left;exact(conj (eq_sym Q) C). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qze3.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
exact(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Entry Nest Buf).
Qed.
End Qz2fb9.

Module Qz2fba.
Import Qz2337 Qz1c08 Qz1c09.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f38 Qz182f Qz1f4d Qz184e Qz1a9 Qz1b4 Qz3d1 Qzf46 Qzf Qz1da Qz81 Qz54 Qz22f1 Qz234c Qz234d Qz2467 Qz2478 Qz24b2 Qz2fb9 Qz2fae Qz2fac Qz24b1 Qz1981 Qze3 Qze97 Qz1e Qzc0d.
Open Scope N_scope.
Import ListNotations.

Section Storage.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64) (Live:state 64 F->Prop).

(* Relocations before another transaction can also leave a cache above
   the block. Only use the small-cache argument when it actually fits. *)
Definition access_evidence (a:state 64 F) frames (byte:N) :=
(exists ws item,witness_storage_cache a bs ws item /\sourceBase<=w2n ws /\cache_placed a ws bs /\
(byte=85 ->exists floor kb address lo inner,write_guard a bs tx msg fence first frames address inner /\
floored_rows a bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner)) \/
((byte=84 ->receipt_cache_owner a bs pl rows n bo arr tx log builder msg fence first /\load_packet_gap a frames) /\
(byte=85 ->store_source a bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first frames) /\
(reserved_chain a bs tx msg fence first frames ->high_cache_gap a msg frames))).

Definition receipt_access_sites :=
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->
Live x ->live_history Live head x ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
forall a u byte,state_frame a=state_frame x ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w byte)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
forall ev rec tail,current_chain x ev rec tail ->
((byte=84 /\reserved_chain a bs tx msg fence first ((ev,rec)::tail)) \/
(byte=85 /\exists y j pc, target_path x y u j pc /\banked_buffer_head start x /\
live_history Live head x /\enters_loop frame_guard y=true /\Live y)) ->
access_evidence a ((ev,rec)::tail) byte.

Lemma access_at_dispatch:
reached Qz1e.entry_call start driver head ->w2n bs<=w2n log ->
(forall x,Live x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first) ->
receipt_access_sites ->
load_packet_site start head lower bs pl rows n bo arr tx log builder msg fence first
(fun x=>payment_history Live head x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) /\
target_edges start head lower bs tx msg fence first (payment_history Live head) pl rows n bo arr log builder.
Proof.
intros At Gap Tables Sites;split.
- intros x Past On Time ((L & H) & Keys & Targets) a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Sites x Past On Time L H Keys Targets a u 84 Eq Visit Fetch Call Low ev rec tail Chain
(or_introl(conj eq_refl R)))as[(ws & item & W & B & P & _)|(Read & _)].
+ refine(load_from_low_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P _ R).
exact(preserve_reservations_frame x a bs tx msg fence first Eq _ (Tables x L)).
+ exact(Read eq_refl).
- intros x y j Past On Run Next (L & H) (Ly & _) Cut Work Bank Keys Targets
pc u op a Path Here Fetch Writer Body ev rec tail Chain Byte.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Bound:lower<=clock u)by(destruct Path as(_ & _ & End);rewrite End in Cut;exact Cut).
destruct(Sites x Past On ltac:(lia) L H Keys Targets a u 85 eq_refl
(Qze3.reached_trans _ _ _ _ _ _ At Here) Fa Body Bound ev rec tail Chain
(or_intror(conj eq_refl(ex_intro _ y(ex_intro _ j(ex_intro _ pc
(conj Path(conj Bank(conj H(conj Next Ly))))))))))as[(ws & item & W & B & P & Rows)|(_ & Store)].
+ destruct(Rows eq_refl)as(floor & kb & address & lo & inner & OK & Facts).
split;[exact(store_from_low_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (write_guard a bs tx msg fence first ((ev,rec)::tail)) W B P Gap Facts OK)|].
intros ReservedAt w q (hp & _ & _ & _ & _ & Cache) p r I base len Rel d size Seg _.
pose proof(proj2(load_from_low_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P
(preserve_reservations_frame x a bs tx msg fence first eq_refl _ (Tables x L)) ReservedAt))as Apart.
exact(Apart hp w q (cache_transfer a (state_frame a) hp w q eq_refl eq_refl eq_refl Cache)
base len d size (ex_intro _ p(ex_intro _ r(conj I Rel))) Seg).
+ exact(Store eq_refl).
Qed.
End Storage.
End Qz2fba.

Module Qz2fbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21bc Qz263a Qz182f Qzd4 Qz189f Qz1f4a Qz3d1 Qz1b51 Qz1374 Qz1b65 Qz1b67 Qz54 Qz55 Qz248b Qz24bc Qz2489 Qz248c Qz2488 Qzf0d Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* After a selfdestruct, a single additional reservation covers the log.
   The deletion array is already covered by the returned chain. *)
Lemma join_active_log (s t:S) ev rec tail l bs tx msg fence first hp more:
current_chain s ev rec tail ->packet_segments s more ->
runtime_tables_owning t bs tx msg fence first more ->
xinv ev rec tail l t ->
destruct_headers s t bs tx msg fence first ev hp ->
exists X,runtime_tables_owning t bs tx msg fence first X /\
(forall b len,more b len ->X b len) /\
forall h d c,gas_cell t ev 88=panSem.Word h ->gas_cell t h 0=panSem.Word d ->
gas_cell t h 16=panSem.Word(n2w c) ->c<dimword 64 ->w2n d<scratchStart ->X d (8*c).
Proof.
intros C Old Rt (_ & ((tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Data & _ & Cap) & _ & _ & _ & _ & Room & _) & _) & _) & _)
(_ & Vector).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt q);lia).
destruct(Vector q data cap Slot Data Cap Small)as[(A & D & K)|(_ & _ & fresh & Post & Yes)].
- exists more;split;[exact Rt|split;[auto|]].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as <-;rewrite Data in Word;injection Word as <-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
apply(Old ev rec tail C ev rec (or_introl eq_refl));right;exists q,cap;auto 8.
- exists(fun b len=>more b len \/fresh b len);split.
+ exact(join_reservations t bs tx msg fence first more fresh Rt Post).
+ split;[auto|].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as <-;rewrite Data in Word;injection Word as <-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
now right.
Qed.

Theorem destruct_packet_post (s t:S) ev rec tail l root stack bs tx msg fence first hp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->receipt_order s ->
preserves_regions s t bs tx msg fence first ->
destruct_headers s t bs tx msg fence first ev hp ->
rj_inv s ev rec tail l bs tx msg fence first t ->
receipt_packet_stack t msg /\packet_owner t bs tx msg fence first /\receipt_order t.
Proof.
intros C N (_ & (_ & Tl & _) & _) Ptr Floor (owns & R & Old) Order Move Headers
(Xt & (del & Dt & DC) & Obs).
pose proof Headers as(Del & Log).
pose proof R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Back:forall b len,packet_allocations t ev b len ->
packet_allocations s ev b len \/w2n hp<=w2n b).
{ intros b len [D|(q & c & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A & V & Z)|(Above & _)];[left;right;exists q,c;auto 8|now right]. }
pose proof(proj1(proj1 Xt))as St.
split.
- refine(packet_survivor s t ev rec tail root stack (above_message msg) C N Tl Floor St Obs _).
intros b len Item;destruct(Back b len Item)as[A|Fresh].
+ exact(Floor ev rec tail C ev rec (or_introl eq_refl) b len A).
+ unfold above_message;lia.
- split.
+ destruct(Move owns R)as(more & Rt & Sub).
assert(P:packet_segments s more).
{ intros e c rest K p r I b len Item;exact(Sub b len (Old e c rest K p r I b len Item)). }
destruct(join_active_log s t ev rec tail l bs tx msg fence first hp more C P Rt Xt Headers)
as(X & RX & InX & Vec).
exists(fun b len=>X b len \/del b len);split.
* exact(join_reservations t bs tx msg fence first X del RX Dt).
* refine(packet_survivor s t ev rec tail root stack (fun b len=>X b len \/del b len) C N Tl _ St Obs _).
-- intros e c rest K p r I b len Item;left;exact(InX b len(P e c rest K p r I b len Item)).
-- intros b len [D|(q & c & S0 & Data & Cap & Small & Low & ->)].
++ right;exact(proj1(DC ev rec (or_introl eq_refl) b len D)).
++ left;exact(Vec q b c S0 Data Cap Small Low).
+ refine(receipt_order_advance s t ev rec tail root stack C N Tl Order St Obs _ _).
* intros Big q d A D Cap.
destruct(Log q d 1 A D Cap ltac:(reflexivity))as[(A0 & D0 & C0)|(_ & Size & _)];[exact(Big q d A0 D0 C0)|lia].
* intros b len Item;destruct(Back b len Item)as[A|Fresh];[now left|right].
intros p r I a n W;pose proof(Bounds a n (Old ev rec tail C p r (or_intror I) a n W));lia.
Qed.

Theorem destruct_packet_return (start x a u y:S) root stack ev rec tail l bs tx msg fence first hp:
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
xinv ev rec tail l a ->heap_ptr_at a hp ->
preserves_regions a u bs tx msg fence first ->
destruct_headers a u bs tx msg fence first ev hp ->
rj_inv a ev rec tail l bs tx msg fence first u ->
packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Ptr Move Headers J.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E,R.
exact(conj E(conj R(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
destruct(destruct_packet_post a u ev rec tail l root stack bs tx msg fence first hp C Nest Xa Ptr
(packet_stack_frame x a msg Begin Floor)(packet_owner_frame x a bs tx msg fence first Begin Own)
(receipt_order_frame x a Begin Order) Move Headers J)as(New & Owned & Ord).
destruct J as(Xu & _ & Obs).
split.
- refine(packet_unchanged_chain start x y ev rec tail l Full Chain Time _
(xinv_data u y root stack ev rec tail l Nest (f_equal(@memory_globals _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(state_frame y)p=memory(state_frame x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(packet_stack_frame u y msg End New)(conj(packet_owner_frame u y bs tx msg fence first End Owned)
(receipt_order_frame u y End Ord))).
Qed.
End Qz2fbb.

Module Qz2fbc.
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
Import Qz1cfc Qz2215 Qz2218 Qz224a Qz263f Qz2212 Qz2207 Qz2206 Qz2249 Qz24e2 Qz263c Qz263e Qz2217 Qz24d3 Qz24d5 Qz22eb Qz182f Qz1f47 Qz2585 Qz105f Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qz23 Qz24e6 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qz2489 Qze3 Qz1828 Qz5 Qz12ab Qz1010 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem transfer_emit_vector input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reserved_log s bs tx msg fence first ev ->ample_log s ev ->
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
heap_ptr_at s hp ->vector_post s z ev l hp bs tx msg fence first.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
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

destruct(Prefix _ (or_introl(or_introl eq_refl)))as(Tables & Cov & _).
destruct(Cov hp Hp)as(cursor & Ptr & Grow & _).
assert(Big:gas_cell s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab & keys & nodes & ord & oc & size & stride & _ & _ & _ &
(q & data & count & cap & S & (V0 & V8 & V16) & _) & _).
rewrite Slot in S;injection S as <-;exact(Ample l data Slot V0). }
destruct(emitter_vector_post input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor
D M0 (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ev Ex Packet Slot Header After
Log Big
(fun owns Rt=>preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt)))
(proj1(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
Ptr Call)as(SlotT & Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above & Rest)];[now left|right;split;[lia|exact Rest]].
Qed.

Theorem transfer_emit_headers input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reserved_log s bs tx msg fence first ev ->ample_log s ev ->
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
heap_ptr_at s hp ->header_post s ev l hp bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(emit_site_branch h x site args At Here)as Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(hp=top)by(unfold heap_ptr_at in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Log Hp Hi ltac:(lia) ltac:(lia))as Seed.
assert(Pre:deletion_prefix s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _ (or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(deletion_cell_location s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base & len & Seg & Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(readable_relocated_branch input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(deletion_emit_call input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Hp ltac:(lia) ltac:(lia) Packet Seed Header
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call Pre)as(_ & _ & Keep).
split;[|split].
- destruct Packet as(tab & keys & nodes & ord & max & size & stride & Pub & _).
exact(Keep tab Pub _ (or_intror(or_introl eq_refl))).
- intros base len (d & keys & nodes & ord & c & S0 & K & N & O & C & Rest).
destruct Packet as(tab & ok & on & oo & oc & size & stride & Pub & _ & (_ & _ & _ & _ & Roof) & _).
assert(Sz:gas_cell z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _ (or_intror(or_introl eq_refl))) Pub).
rewrite Sz in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell z tab i=gas_cell s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(transfer_emit_vector input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.

Theorem transfer_deletion_headers input ctxt initial k main cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reserved_log s bs tx msg fence first ev ->ample_log s ev ->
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
heap_ptr_at s cursor ->header_post s ev l cursor bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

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
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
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
destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

assert(cursor=hp)by(unfold heap_ptr_at in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(deletion_vector_headers s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call Slot Prev _).
refine(before_deletion h x site args (fun u=>vector_post s u ev l hp bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(vector_post_keep s u w ev l hp bs tx msg fence first Pre _ _).
+ unfold log_header_frame,gas_cell;rewrite(f_equal fst Data:memory w=memory u);auto.
+ intros owns Rt;refine(runtime_tables_heap_frame u w bs tx msg fence first owns Rt Dm By _ _).
* intros name _;now rewrite(f_equal snd Data:globals w=globals u).
* intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(watch_header s mid ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as(Pub & Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(transfer_emit_vector input ctxt initial k main hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l
bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ A) C Ent)as Into.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End Qz2fbc.

Module Qz2fbd.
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
Import Qz1cfc Qz263a Qz2643 Qz2646 Qz263e Qz22eb Qz1f47 Qzf0c Qz1899 Qz189f Qz1a9 Qz3d1 Qz127b Qz23 Qz24e6 Qzd52 Qz1b51 Qz24e7 Qz24f3 Qz18 Qz1374 Qz2ac Qz5d5 Qz81 Qz2489 Qz2fbc Qz1981 Qz5 Qz12ab Qz1e Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem destruct_packet_site input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->receipt_order s ->
destruct_headers s t bs tx msg fence first ev hp /\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start U P Site Fetch Run Time (Floor & Order & Handles) Links Target Journal
(rt & sk & rest & ll & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(_ & _ & (Startup & _ & Access & _) & _) &
_ & (R0 & Reads & Fields & Linked) & _) Before After Chain Nest X Hp Buf C Log O.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links))) Handles))). }
assert(Init:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(proj1(O ev rec tail Chain))as Big.
split.
2:{ exact(proj1(indexed_destruct_chain_complete input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms (reached_root _ _) Fetch B Target Order Floor Cut Init Journal Log Buf
(proj1(receipt_order_log s ev rec tail l O Chain X)) t Run)). }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof X as(Live & (Packet & _) & _ & Slot).
refine(header_post_result s ev l hp bs tx msg fence first t Slot _).
refine(header_dispatch s ev rec l hp bs tx msg fence first frame_dispatch_call s t lower
Ms (proj1 Live) (reached_root _ _) Fetch Fr Gap (executing_stack_floor s ev rec Live) Slot Packet Cut _ Run).
intros h site name args x body ls ret v z Hit Eq Name At Here Pre En Call Bound.
change(List.In name (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(destruct_prefix_headers input ctxt s0 k frame_dispatch_call s hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms (reached_root _ _) Fetch B Target Floor Order Cut Init Journal h site name args x body ls ret v z Hit Eq Prefix At Here En Call Bound Pre).
- exact(transfer_emit_headers input ctxt s0 k frame_dispatch_call hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms (reached_root _ _) Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
- exact(transfer_deletion_headers input ctxt s0 k frame_dispatch_call hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms (reached_root _ _) Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End Qz2fbd.

Module Qz2fbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qzf64 Qz1b6d Qz20a8 Qz205d Qz1377 Qzd4 Qz1893 Qz188f Qz1f4a Qz4a Qz1376 Qz3d1 Qz8b1 Qz1374 Qz188c Qze93 Qz248b Qz2489 Qz248c Qz2488 Qzf0d Qz5 Qz3b9 Qz3ca Qz159 Qz1375.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Section Cleanup.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Definition pop_origin (u t:S) parent (hp:word 64):Prop:=
(forall b len,relocated_segment t parent b len ->relocated_segment u parent b len \/w2n hp<=w2n b) /\
exists l,gas_cell u parent 88=panSem.Word l /\gas_cell t parent 88=panSem.Word l /\
forall top,heap_ptr_at t top ->vector_origin u t l (w2n hp) top.



(* The table group can grow or roll back. Only regions actually added
   to the surviving parent's packet need a new reservation. *)
Definition pop_reservations (s t:S) ev bs tx msg fence first:=
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
packet_segments s owns ->
exists more,runtime_tables_owning t bs tx msg fence first more /\
(forall b len,owns b len ->more b len) /\
(forall b len,packet_allocations t ev b len ->~packet_allocations s ev b len ->more b len).

Lemma pop_packet_state (s t:S) child top ev rec tail root stack bs tx msg fence first hp stop:
current_chain s child top ((ev,rec)::tail) ->
nested_frames root stack ((child,top)::(ev,rec)::tail) ->
packet_state s child top ((ev,rec)::tail) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->receipt_order s ->
heap_ptr_at s hp ->heap_ptr_at t stop ->startup_stack t ev rec ->observed_equal s t ev rec ->
pop_origin s t ev hp ->pop_reservations s t ev bs tx msg fence first ->
receipt_packet_stack t msg /\packet_owner t bs tx msg fence first /\receipt_order t.
Proof.
intros Current Nested (_ & All & _) Floor (owns & Reg & Seg) Old Ptr Stop (Et & Ct & _) Obs Origin Move.
destruct(Move owns Reg Seg)as(more & New & Sub & Add).
destruct Reg as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & Room & Limit & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Advance:forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b).
{ destruct Origin as(Del & v & Pre & Post & Vec).
intros b len [I|(l & cap & Slot & Data & Size & Small & Low & Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec stop Stop b cap Data Size Small)as[(D & C)|(Above & _)];[|now right].
left;right;exists v,cap;auto 8. }
destruct Origin as(_ & l & Slot & End & Vec).
destruct(Old child top _ Current)as(_ & (Big & Prior & Before) & _).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec ((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest & Eq);injection Eq as <- <- <-;exact Rest. }
assert(Full:tail_full s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Only:forall e q rest,current_chain t e q rest ->e=ev /\q=rec /\rest=tail).
{ intros e q rest(E & R & Chain).
unfold active_child in Et,E;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,packet_allocations t p b len ->packet_allocations s p b len).
{ intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)). }
split.
- intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
+ injection Pair as <- <-;destruct(Advance b len Item)as[A|Fresh];[|lia].
exact(Floor child top _ Current ev rec (or_intror(or_introl eq_refl)) b len A).
+ exact(Floor child top _ Current p r (or_intror(or_intror I)) b len (Back p r I b len Item)).
- split.
+ exists more;split;[exact New|].
intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
* injection Pair as <- <-;destruct(classic(packet_allocations s ev b len))as[A|Fresh].
-- exact(Sub b len(Seg child top _ Current ev rec (or_intror(or_introl eq_refl)) b len A)).
-- exact(Add b len Item Fresh).
* exact(Sub b len(Seg child top _ Current p r (or_intror(or_intror I)) b len (Back p r I b len Item))).
+ intros e q rest Next;destruct(Only _ _ _ Next)as(-> & -> & ->).
split.
* intros v d V D Cap;rewrite End in V;injection V as <-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Vec stop Stop d 1 D Cap Small)as[(D0 & C0)|(_ & _ & Size & _)];[exact(Big l d Slot D0 C0)|lia].
* split.
-- refine(packet_order_back s t tail Prior _ Back).
intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(ample_parked s t ev p r High Fr Above (Full p r I)).
-- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|].
pose proof(Bounds a n(Seg child top _ Current p r (or_intror(or_intror I)) a n Back));lia.
Qed.
End Cleanup.
End Qz2fbe.

Module Qz2fbf.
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
Import Qz2936 Qz292a Qz182f Qz2935 Qz292c Qz1f46 Qzd4 Qz1 Qz2b2 Qz4a Qzde Qz1376 Qz1305 Qz1323 Qz18 Qz1364 Qz2fbe Qz1981 Qz1377 Qz5 Qz134c Qz159.
Import Qz136c Qz1f4a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

(* A stack push can write between the log and the frame. Only these
   header fields, already covered by packet ownership, must be stable. *)
Definition pop_headers {F}(x y:state 64 F) ev:=
gas_cell y ev 136=gas_cell x ev 136 /\gas_cell y ev 88=gas_cell x ev 88 /\
(forall tab,gas_cell y ev 136=panSem.Word tab ->forall i,i<=80 ->gas_cell y tab i=gas_cell x tab i) /\
(forall l,gas_cell y ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->gas_cell y l i=gas_cell x l i).

Lemma owned_pop_headers {F}(x y:state 64 F) ev rec:
full_packet x ev rec ->
(forall q,owned_packet_cell x ev q ->memory y q=memory x q) ->
pop_headers x y ev.
Proof.
intros(tab & k & n & o & c & z & w & Pub & _ & (_ & _ & _ & _ & Top) & _) Keep.
assert(D:gas_cell y ev 136=gas_cell x ev 136)by(apply Keep;left;exists tab;split;[exact Pub|right;now left]).
assert(L:gas_cell y ev 88=gas_cell x ev 88)by(apply Keep;left;exists tab;split;[exact Pub|now left]).
refine(conj D(conj L(conj _ _))).
- intros t Slot i Hi;rewrite D,Pub in Slot;injection Slot as <-.
apply Keep;left;exists tab;split;[exact Pub|right;right;left].
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- intros l Slot i I;rewrite L in Slot.
apply Keep;right;exists l;split;[exact Slot|exists i;split;[destruct I as[->| ->];cbn;auto|reflexivity]].
Qed.

Lemma pop_headers_deletion {F}(x y:state 64 F) ev:
pop_headers x y ev ->
forall b len,relocated_segment y ev b len ->relocated_segment x ev b len.
Proof.
intros(Pub & _ & Copy & _) b len (d & k & n & o & c & S0 & K & N & O & C & Rest).
rewrite (Copy d S0) in K,N,O,C by lia.
exists d,k,n,o,c;rewrite <-Pub;auto 8.
Qed.

Lemma pop_headers_back {F}(x y:state 64 F) ev:
pop_headers x y ev ->
(forall b len,packet_allocations y ev b len ->packet_allocations x ev b len) /\
forall v d cap,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w cap) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w cap).
Proof.
intros H;pose proof H as(_ & Slot & _ & Copy).
assert(Log:forall v d cap,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w cap) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w cap)).
{ intros v d c S0 D C;rewrite <-Slot,<-(Copy v S0 0),<-(Copy v S0 16) by auto;auto. }
split;[|exact Log].
intros b len [I|(v & c & S0 & D & Size & More)].
- left;exact(pop_headers_deletion x y ev H b len I).
- destruct(Log v b c S0 D Size)as(A & B & C);right;exists v,c;auto 8.
Qed.

Lemma pop_between (s u z t:T) ev rec (hp h endhp:word 64) bs tx msg fence first:
frame_record ev ->full_packet u ev rec ->full_packet t ev rec ->
pop_headers s u ev ->
pop_headers z t ev ->
heap_ptr_at z endhp ->w2n hp<=w2n h ->
(forall top,heap_ptr_at t top ->w2n endhp<=w2n top) ->
collection_origin u z ev h ->return_reservation u z bs tx msg fence first ev ->
preserves_reservations z t bs tx msg fence first ->
pop_origin s t ev hp /\return_reservation s t bs tx msg fence first ev.
Proof.
intros Fr Before After Prefix Suffix Stop Floor Grow (Del & v & Open & Close & Vec) Add Pass.
destruct(pop_headers_back s u ev Prefix)as(Past & Pre).
destruct(pop_headers_back z t ev Suffix)as(Back & Post).
split.
- split.
+ intros b len D.
destruct(Del b len (pop_headers_deletion z t ev Suffix b len D))as[Old|New].
* left;exact(pop_headers_deletion s u ev Prefix b len Old).
* right;lia.
+ destruct Before as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (p & d & n & c & P & (D & _ & C) & _) & _).
destruct After as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & e & m & k & Q & (E & _ & K) & _) & _).
rewrite Open in P;injection P as <-.
pose proof(proj1(Post q e k Q E K))as H;rewrite Close in H;injection H as <-.
exists v;split;[exact(proj1(Pre v d c Open D C))|split;[exact Q|]].
intros top Ptr b cap Data Size Small.
destruct(Post v b cap Q Data Size)as(_ & B & L).
destruct(Vec endhp Stop b cap B L Small)as[(D0 & C0)|(A & Z & Min & Extra)].
* left;exact(proj2(Pre v b cap Open D0 C0)).
* right;specialize(Grow top Ptr);split;[lia|split;[lia|split;[exact Min|]]].
destruct Extra as[Big|One];[now left|right;exact(proj2(proj2(Pre v d 1 Open D One)))].
- intros b len A Min.
destruct(reservation_suffix u z t bs tx msg fence first ev Add Pass Back b len A Min)as[Old|New].
+ left;exact(Past b len Old).
+ now right.
Qed.

Lemma pop_same (s t:T) ev rec hp bs tx msg fence first:
frame_record ev ->full_packet t ev rec ->
pop_headers s t ev ->
pop_origin s t ev hp /\return_reservation s t bs tx msg fence first ev.
Proof.
intros Fr Packet Same.
destruct(pop_headers_back s t ev Same)as(Back & Header).
split;[|intros b len A Size;left;exact(Back b len A)].
split;[intros b len A;left;exact(pop_headers_deletion s t ev Same b len A)|].
destruct Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d & n & c & P & (D & _ & C) & _) & _).
exists q;split;[exact(proj1(Header q d c P D C))|split;[exact P|]].
intros top Ptr b cap Data Size Small;left;exact(proj2(Header q b cap P Data Size)).
Qed.

Theorem pop_merge (s u z t:T) child parent previous bs pl rows n bo arr tx log builder msg fence first frames (hp:word 64):
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,z) ->
full_packet t parent previous ->
pop_headers s u parent ->
pop_headers z t parent ->
(forall h,heap_ptr_at u h ->w2n hp<=w2n h) ->
(forall endhp top,heap_ptr_at z endhp ->heap_ptr_at t top ->w2n endhp<=w2n top) ->
preserves_reservations z t bs tx msg fence first ->
pop_origin s t parent hp /\return_reservation s t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch Ev I Logs Floor Run Final Prefix Suffix Low Grow Pass.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _).
destruct(success_heap_growth u z h M Ptr Al Limit Run)as(top & P & A & Span).
exact(pop_between s u z t parent previous hp h top bs tx msg fence first Fr Pk Final Prefix Suffix
P (Low h Ptr) (fun last=>Grow top last P)
(return_collection u z parent previous h child M Fr Above Ev Ch Ptr Limit Al Pk Run)
(merge_reservation u z child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor Run) Pass).
Qed.
End Qz2fbf.

Module Qz2fc0.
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
Import Qz21bc Qz2936 Qz182f Qz1f47 Qz25ae Qzd4 Qz1 Qz2b2 Qz1f4a Qzde Qz1376 Qz3d1 Qz1305 Qz1323 Qz18 Qz248c Qz2fbe Qz2fbf Qz2488 Qz1981 Qz5 Qz159.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

(* Recover the two reservations at the actual merge from ownership at
   the iteration head. Both allocations are described by the same header. *)
Lemma pop_merge_inputs (s u:T) child top parent prev rest bs tx msg fence first:
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
frame_record parent ->full_packet u parent prev ->
pop_headers s u parent ->
preserves_regions s u bs tx msg fence first ->
reserved_chain u bs tx msg fence first [(parent,prev)] /\
reserved_log u bs tx msg fence first parent.
Proof.
intros C Floor (owns & R & Seg) Fr Full Same Pass.
destruct(Pass owns R)as(more & Ru & Sub).
destruct(pop_headers_back s u parent Same)as(Back & _).
assert(Both:forall b len,packet_allocations u parent b len ->more b len /\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[apply Sub;exact(Seg child top _ C parent prev (or_intror(or_introl eq_refl)) b len Old)|
exact(Floor child top _ C parent prev (or_intror(or_introl eq_refl)) b len Old)]. }
split.
- exists more;split;[exact Ru|].
intros p r [Eq|[]] b len Part;injection Eq as <- <-;exact(Both b len (or_introl Part)).
- intros l data cap Slot Data Size Small Low.
assert(A:packet_allocations u parent data (8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item & High);split;[exact High|exists more;auto].
Qed.

Theorem pop_merge_effect (s u z t:T) child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
frame_record parent ->w2n child+280<=w2n parent ->
full_packet u parent prev ->full_packet t parent prev ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,u)=(None,z) ->
pop_headers s u parent ->
pop_headers z t parent ->
(forall hp h,heap_ptr_at s hp ->heap_ptr_at u h ->w2n hp<=w2n h) ->
(forall endhp stop,heap_ptr_at z endhp ->heap_ptr_at t stop ->w2n endhp<=w2n stop) ->
preserves_regions s u bs tx msg fence first ->preserves_reservations z t bs tx msg fence first ->
preserves_regions s t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell z msg i=gas_cell u msg i) /\
(forall hp,heap_ptr_at s hp ->pop_origin s t parent hp) /\
return_reservation s t bs tx msg fence first parent.
Proof.
intros C Floor Own Fr Gap Full Next M Ch I Run Prefix Suffix Low Grow Pass End.
destruct(pop_merge_inputs s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)
as(Chain & LogSpace).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
change(w2n h<=scratchStart)in Limit.
destruct(reserved_log_facts u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia) LogSpace)
as(Logs & Base).
destruct(success_reservations u z child parent prev bs pl rows n bo arr tx log builder msg fence first [(parent,prev)]
Chain (or_introl eq_refl) Full M Fr Gap Ch I Logs Base Run)as(Move & Words).
split.
- intros owns R;destruct(Pass owns R)as(more & U & Sub).
exists more;exact(conj(End more (Move more U))Sub).
- split;[exact Words|].
assert(H:forall hp,heap_ptr_at s hp ->pop_origin s t parent hp /\return_reservation s t bs tx msg fence first parent).
{ intros hp P;exact(pop_merge s u z t child parent prev bs pl rows n bo arr tx log builder msg fence first [(parent,prev)] hp
Chain (or_introl eq_refl) Full M Fr Gap Ch (proj1(proj1 I)) I Logs Base Run Next Prefix Suffix
(fun p=>Low hp p P) Grow End). }
destruct Own as(_ & (hp & _ & _ & _ & P & _) & _).
exact(conj(fun x Q=>proj1(H x Q))(proj2(H hp P))).
Qed.
End Qz2fc0.

Module Qz2fc1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qz21bc Qz25ff Qz28e5 Qz1f4a Qz1376 Qz3d1 Qz1b67 Qz2489 Qz2fbe Qzf0d Qz5 Qz159.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

(* The log vector doubles on growth. The previous capacity cannot be
   one, so even the first heap vector covers at least three words. *)
Lemma reserve_pop_growth {F}(s t:state 64 F) ev rec bs tx msg fence first hp stop:
full_packet s ev rec ->full_packet t ev rec ->heap_ptr_at t stop ->ample_log s ev ->
pop_origin s t ev hp ->
preserves_regions s t bs tx msg fence first ->
(forall b len,packet_allocations t ev b len ->24<=len ->
packet_allocations s ev b len \/
(w2n msg+176<=w2n b /\exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns b len)) ->
pop_reservations s t ev bs tx msg fence first.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d0 & count & cap0 & Slot0 & (Data0 & _) & _) & _) (tab & k & n & o & c & z & w & Pub & Ready & _) Ptr Big
(_ & l & Pre & Post & Vec) Pass Growth owns R Seg.
destruct(Pass owns R)as(more & T & Sub).
exists(fun b len=>more b len \/(packet_allocations t ev b len /\~packet_allocations s ev b len)).
split;[|split;[intros b len H;left;exact(Sub b len H)|intros b len A Miss;right;exact(conj A Miss)]].
refine(collect_reservations t bs tx msg fence first more _ T _).
intros b len [I|(A & New)];[exists more;auto|].
assert(Room:24<=len).
{ destruct A as[D|(v & cap & Slot & Data & Size & Small & Low & ->)].
- exact(proj1(ready_extent t ev tab k n o c z w Pub Ready stop Ptr b len D)).
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec stop Ptr b cap Data Size Small)as[(D & C)|(_ & _ & _ & [Min|One])].
+ exfalso;apply New;right;exists l,cap;auto 8.
+ lia.
+ rewrite Pre in Slot0;injection Slot0 as <-;exfalso;exact(Big l d0 Pre Data0 One). }
destruct(Growth b len A Room)as[Old|(_ & Back)];[contradiction|exact Back].
Qed.
End Qz2fc1.

Module Qz2fc2.
Import Qz24b3 Qz2f76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206a Qz188e Qz1b6d Qz21bc Qz2936 Qz28ca Qz29ba Qz28e6 Qz29bc Qz1f4d Qzd4 Qz450 Qz1893 Qz188f Qz4a Qz1b9 Qz1b3 Qz1b4 Qzde Qz1376 Qz3d1 Qz23 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2ac Qz1b67 Qz5d5 Qze93 Qz81 Qz2489 Qz248c Qz2fc1 Qz2fbe Qz2488 Qz1377 Qz1646 Qze3 Qz5 Qz1e Qz3ca Qz159 Qz1375.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma receipt_order_for_sep (y:T) frames:
packet_order y frames ->packets_ordered y frames.
Proof.
induction frames as[|[ev rec] tail IH];[exact(fun h=>h)|].
intros(_ & Old & High);exact(conj(IH Old)High).
Qed.

Definition receipt_pop_effect (x y:T) bs tx msg fence first parent prev (rest:list(word 64*word 64)):=
full_packet y parent prev /\
(forall p r,List.In(p,r)rest ->parked_words x y p) /\

preserves_regions x y bs tx msg fence first /\
(forall hp,heap_ptr_at x hp ->pop_origin x y parent hp) /\
return_reservation x y bs tx msg fence first parent.

Lemma receipt_pop_resume input ctxt s0 k cut head bs tx msg fence first (x y:T) j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1e.entry_call start(cut+1) ->
saved_pair_words Qz1e.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1e.entry_call start driver head ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
gas_cell y msg 32=gas_cell x msg 32 /\receipt_pop_effect x y bs tx msg fence first parent prev rest) ->
gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:current_chain x child rec ((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl))as(Above & Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(nested_frame_geometry _ _ _ Sub)as((_ & Gap & _) & _).
assert(St:startup_stack y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia) St Obs)as(Target & Parent & Keep & Pass & Origin & New).
split;[exact Target|].
pose proof Own as(_ & (hp & _ & _ & _ & Hp & _) & _).
specialize(Origin hp Hp).
destruct(proj2 Full _ _ _ C)as((old & _ & Packet & _) & (l & Place & Slot) & _).
assert(Placed:bank_placement y parent prev l /\gas_cell y parent 88=panSem.Word l).
{ split.
- intros base cap B Size.
apply(Place base cap).
+ rewrite <-B;unfold gas_cell;symmetry;apply W;right;exists 8;split;[now left|reflexivity].
+ rewrite <-Size;unfold gas_cell;symmetry;apply W;right;exists 232;split;[cbn;auto 6|reflexivity].
- destruct Origin as(_ & v & Open & Close & _);rewrite Slot in Open;injection Open as <-;exact Close. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Ct:current_chain y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl & T0);injection T0 as <- <- <-.
exact(transport_spill_links x y parent prev _ _ More (proj1(nested_link_cells _ _ _ _ _ Sub)) Obs). }
pose proof Own as(owns & R & _).
destruct(Pass owns R)as(_ & (stop & _ & _ & _ & Stop & _) & _).
destruct(Order child rec _ C)as(_ & (Big & _) & _).
pose proof(reserve_pop_growth x y parent prev bs tx msg fence first hp stop
(proj1(proj2 Packet) parent prev (or_introl eq_refl)) Parent Stop Big Origin Pass New)as Move.
pose proof(pop_packet_state x y child rec parent prev rest root _ bs tx msg fence first hp stop
C N Packet Floor Own Order Hp Stop St Obs Origin Move)as Post.
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M
(reached_trans _ _ _ _ _ _ H (buffer_prefix_reached head x Pre))).
assert(Tail:tail_full y rest).
{ refine(tail_full_reserved x y root stack0 parent prev rest hp Sub
(fun p r I=>proj1(proj2 Packet) p r (or_intror I)) Hp
(proj1(evaluate_invariants _ _ _ _ Run)) _ _ (fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(resuming_marked_heap_floor frame_iteration (dec_clock x) y low _ (proj1 Mx) _ _ _ A Run Logic.I);
vm_compute;reflexivity.
- intros q Hi;apply Obs;split;[now right|];intro Eq;subst q.
rewrite frame_slot_offset in Hi by(pose proof(w2n_lt parent);lia);lia. }
pose proof(receipt_order_for_sep y _ (proj2(proj2 Post) parent prev rest Ct))as Ord.
pose proof(ordered_active_sep y parent prev rest Ord Parent Tail)as Sep.
split;[|exact Post].
exact(resume_packet start x y (cut+1) child rec parent prev rest M (declaration_base _ _ _ D)
U P ltac:(lia) ltac:(lia) Full C Obs St R9 (conj Parent(conj Tail Sep)) (ex_intro _ l Placed)).
Qed.
End Qz2fc2.

Module Qz2fc3.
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
Import Qz21bc Qz2fbf Qz1f47 Qz29cb Qz21f1 Qz1 Qz2b2 Qzde Qz1376 Qz3d1 Qz1305 Qz1323 Qz18 Qz2489 Qz248c Qz2fc0 Qz2488 Qz1377 Qz5 Qz670 Qz159.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

(* All older frame allocations precede every allocation of the parent.
   The merge therefore cannot touch their heap-resident deletion rows. *)
Lemma pop_success_parked (s u z:T) child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->receipt_order s ->
frame_record parent ->w2n child+280<=w2n parent ->
full_packet u parent prev ->mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,u)=(None,z) ->
pop_headers s u parent ->
preserves_regions s u bs tx msg fence first ->
full_packet z parent prev /\
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment s p b len ->
forall q,contained_word b len q ->memory z q=memory u q).
Proof.
intros C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass.
destruct(pop_merge_inputs s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)
as(Chain & Logs).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
split;[exact(returned_collection_full u z parent prev h child M Fr Gap (proj1(proj1 I)) Ch Ptr Limit Al Full Run)|].
change(w2n h<=scratchStart)in Limit.
destruct(reserved_log_facts u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia) Logs)
as(Log & Base).
destruct(Order child top _ C)as(_ & (_ & _ & Earlier) & _).
destruct(Own)as(owns & R & Seg).
destruct(Pass owns R)as(more & Ru & Sub).
destruct Ru as(h' & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
intros p r Old b len Part q Cell.
refine(protected_success_word u z child parent prev bs pl rows n bo arr tx log builder msg fence first [(parent,prev)]
Chain (or_introl eq_refl) Full M Fr Gap Ch I Log Base h old fresh warm L Run q (or_intror _)).
pose proof(Seg child top _ C p r (or_intror(or_intror Old)) b len (or_introl Part))as A.
destruct(Fit b len (Sub b len A))as(_ & _ & Roof).
unfold contained_word in Cell;split;[lia|].
intros a size Item;left.
pose proof(proj1(pop_headers_back s u parent Prefix) a size Item)as Back.
pose proof(Earlier a size Back p r Old b len (or_introl Part));lia.
Qed.
End Qz2fc3.

Module Qz2fc4.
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
Import Qz21bc Qz182f Qz1 Qz2b2 Qzde Qz1376 Qz3d1 Qz1305 Qz1323 Qz18 Qz136c Qz2489 Qz248c Qz2fc0 Qz2fc2 Qz2fc3 Qz2fbf Qz2488 Qz3ab Qz1377 Qz5 Qz670 Qz134c Qz159 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

(* Only the merge may move the parent's collections. Keep the older
   deletion segments indexed by the original iteration head throughout. *)
Definition pop_span {F}(s u z:state 64 F) parent (rest:list(word 64*word 64)):=
memaddrs z=memaddrs u /\
(forall low,allocated_through low(globals u) ->allocated_through low(globals z)) /\
(forall p,owned_packet_cell u parent p ->memory z p=memory u p) /\
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment s p b len ->
forall q,contained_word b len q ->memory z q=memory u q).

Definition pop_paths {F}(s t:state 64 F) child parent prev rest bs tx msg fence first:=
(pop_span s s t parent rest /\preserves_regions s t bs tx msg fence first) \/
exists u z pl rows n bo arr log builder,
mapped u /\has_word u(strlit "child")child /\
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first /\
evaluate(incorporate_success_call,u)=(None,z) /\
pop_span s s u parent rest /\pop_span s z t parent rest /\
preserves_regions s u bs tx msg fence first /\preserves_reservations z t bs tx msg fence first.

Lemma pop_span_heap (s u z:T) parent rest:
pop_span s u z parent rest ->
forall h k,heap_ptr_at u h ->w2n h<=w2n heap_limit ->heap_ptr_at z k ->w2n h<=w2n k.
Proof.
intros(_ & Grow & _) h k H Lim K.
destruct(Grow (w2n h)(ex_intro _ h (conj H (conj (N.le_refl _) Lim))))as(t & P & L & _).
unfold heap_ptr_at in K;rewrite K in P;injection P as <-;exact L.
Qed.

Lemma pop_without_merge (s t:T) parent prev rest bs tx msg fence first:
frame_record parent ->full_packet s parent prev ->
pop_span s s t parent rest ->preserves_regions s t bs tx msg fence first ->
receipt_pop_effect s t bs tx msg fence first parent prev rest.
Proof.
intros Fr Before (D & Grow & Words & Park) Pass.
pose proof(owned_pop_headers s t parent prev Before Words)as Band.
pose proof(full_packet_frame s t parent prev Before D Grow Words)as After.
refine(conj After(conj (fun p r I b len=>Park p r I b len)(conj Pass(conj _ _)))).
- intros hp _;exact(proj1(pop_same s t parent prev hp bs tx msg fence first Fr After Band)).
- exact(proj2(pop_same s t parent prev (n2w 0) bs tx msg fence first Fr After Band)).
Qed.

Lemma pop_with_merge (s u z t:T) child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->receipt_order s ->
frame_record parent ->w2n child+280<=w2n parent ->
full_packet s parent prev ->mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,u)=(None,z) ->
pop_span s s u parent rest ->pop_span s z t parent rest ->
preserves_regions s u bs tx msg fence first ->preserves_reservations z t bs tx msg fence first ->
receipt_pop_effect s t bs tx msg fence first parent prev rest.
Proof.
intros C Floor Own Order Fr Gap Before M Ch I Run First Last Pass End.
pose proof First as(D & G & Keep & Park).
pose proof Last as(D' & G' & Keep' & Park').
pose proof(owned_pop_headers s u parent prev Before Keep)as Prefix.
pose proof(full_packet_frame s u parent prev Before D G Keep)as Full.
destruct(pop_success_parked s u z child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass)as(Merged & Protected).
pose proof(owned_pop_headers z t parent prev Merged Keep')as Suffix.
pose proof(full_packet_frame z t parent prev Merged D' G' Keep')as After.
assert(Low:forall hp h,heap_ptr_at s hp ->heap_ptr_at u h ->w2n hp<=w2n h).
{ destruct Own as(_ & (hp & _ & _ & _ & Ptr & _ & Limit & _) & _).
intros x h H K;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exact(pop_span_heap s s u parent rest First hp h Ptr Limit K). }
assert(Grow:forall h stop,heap_ptr_at z h ->heap_ptr_at t stop ->w2n h<=w2n stop).
{ destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _).
destruct(success_heap_growth u z hp M Ptr Al Limit Run)as(h & P & _ & _ & Hi).
intros k stop H T0;unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
exact(pop_span_heap s z t parent rest Last h stop P Hi T0). }
destruct(pop_merge_effect s u z t child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Fr Gap Full After M Ch I Run Prefix Suffix Low Grow Pass End)as(Move & _ & Origin & Add).
refine(conj After(conj _ (conj Move(conj Origin Add)))).
intros p r Old b len Part q Cell.
now rewrite(Park' p r Old b len Part q Cell),(Protected p r Old b len Part q Cell),(Park p r Old b len Part q Cell).
Qed.
End Qz2fc4.

Module Qz2fc5.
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
Import Qz1372 Qz21bc Qz1833 Qz182f Qz184b Qz29bc Qzd4 Qz4a Qzde Qz1376 Qz3d1 Qz1b67 Qz136f Qz197f Qz248c Qz2fc4 Qz2488 Qz1981 Qz1377 Qz5 Qz159 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma pop_span_join (s u z:T) parent prev rest:
full_packet s parent prev ->pop_span s s u parent rest ->
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment s p b len ->relocated_segment u p b len) ->
pop_span u u z parent rest ->pop_span s s z parent rest.
Proof.
intros P (D & Grow & Keep & Park) Lift (Dz & Gz & Kz & Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite <- (Keep q Q);apply Kz.
refine(owned_cell_transfer u s parent prev q (full_packet_frame s u parent prev P D Grow Keep) _ Q).
intros b B;symmetry;exact(Keep b (owned_cell_transfer s u parent prev b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite (Z p r Old b len (Lift p r Old b len Part) q Cell);exact(Park p r Old b len Part q Cell).
Qed.

Definition pop_transfer {F}(en mid:state 64 F) parent prev rest bs tx msg fence first:=
full_packet en parent prev /\pop_span en en mid parent rest /\
preserves_regions en mid bs tx msg fence first /\
forall p q,List.In(p,q)rest ->forall b len,relocated_segment en p b len ->relocated_segment mid p b len.

Lemma transfer_pop_paths (en mid t:T) child parent prev rest bs tx msg fence first:
pop_transfer en mid parent prev rest bs tx msg fence first ->
pop_paths mid t child parent prev rest bs tx msg fence first ->
pop_paths en t child parent prev rest bs tx msg fence first.
Proof.
intros(F & First & Pass & Lift)[(Span & Rest)|(u & z & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & Span & (D & G & W & Park) & R & End)].
- left;exact(conj(pop_span_join en mid t parent prev rest F First Lift Span)
(regions_compose en mid t _ _ _ _ _ Pass Rest)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj(pop_span_join en mid u parent prev rest F First Lift Span)
(conj _ (conj(regions_compose en mid u _ _ _ _ _ Pass R)End))))))).
exact(conj D(conj G(conj W(fun p q H b len L=>Park p q H b len(Lift p q H b len L))))).
Qed.

Lemma pop_epilogue_transfer (s u:T) parent prev rest bs tx msg fence first:
frame_record parent ->scratchStart<=w2n prev ->
full_packet s parent prev ->tail_full s rest ->
(forall p r,List.In(p,r)rest ->frame_record p) ->
epilogue_protected s u ->preserves_reservations s u bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->parked_words s u p) ->
pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros Fr Low Full Older Frames (High & _ & D & Grow) Pass Park.
change(w2n heap_limit)with scratchStart in High.
assert(Span:pop_span s s u parent rest).
{ refine(conj D(conj Grow(conj _ (fun p r I b len=>Park p r (or_intror I) b len)))).
pose proof Full as(tab & k & n & o & cap & z & w & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros q Q;pose proof(full_pair s parent prev Full)as Pair.
destruct(pair_cells_above s parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(packet_heap_reserved s parent prev hp q Pair Fr H Q Below)as(b & len & Part & Cell).
exact(Park parent prev (or_introl eq_refl) b len Part q Cell).
- apply High;lia. }
assert(Lift:forall p r,List.In(p,r)rest ->forall b len,relocated_segment s p b len ->relocated_segment u p b len).
{ intros p r I b len A.
destruct(Frames p r I)as(P & Roof & _).
destruct(Older p r I)as(tab & k & n & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof.
assert(Slot:gas_cell u p 136=gas_cell s p 136).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(relocated_back_five u s p tab b len (eq_trans Slot Pub) (eq_sym Slot) _ A).
intros i [<-|[<-|[<-|[<-|[]]]]];symmetry;apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt p);lia);lia. }
assert(Pre:preserves_regions s u bs tx msg fence first).
{ intros owns R;exists owns;exact(conj(Pass owns R)(fun b len A=>A)). }
exact(conj Full(conj Span(conj Pre Lift))).
Qed.

Lemma pop_journal_transfer (start s u:T) child rec parent prev rest bs tx msg fence first log:
current_chain s child rec ((parent,prev)::rest) ->
packet_full_head start s ->packet_owner s bs tx msg fence first ->
frame_record parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->frame_record p) ->
epilogue_protected s u ->preserves_reservations s u bs tx msg fence first ->
group_pass s u log ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment s p b len ->
journal_group s log b len) ->
pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros C Head (owns & R & Seg) Fr Low Older Prot Pass Journal Clear.
destruct(proj2 Head _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
refine(pop_epilogue_transfer s u parent prev rest bs tx msg fence first Fr Low
(Packets parent prev (or_introl eq_refl)) (fun p r I=>Packets p r (or_intror I)) Older Prot Pass _).
intros p r Old b len Part.
destruct R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len (Seg child rec _ C p r (or_intror Old) b len (or_introl Part)))as(Base & Size & Roof).
assert(Bound:forall hp,heap_ptr_at s hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;exact Roof. }
exact(proj2(Journal b len (fun _=>False) Base Size Bound (Clear p r Old b len Part))).
Qed.
End Qz2fc5.

Module Qz2fc6.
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

Import Qz182f Qz107e Qz46c Qz17c Qz2ee Qz3c9 Qz3c8 Qz2c2 Qzde Qz8b1 Qz18 Qze93 Qz54 Qz3ab Qz1576 Qz1828 Qz5 Qze63 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition pop_catch_effect {F}(s t:state 64 F) ev rec:=
memaddrs t=memaddrs s /\
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) /\
(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
(forall a,handler_outside ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.

Lemma catch_effect {F}(s t:state 64 F) ev rec:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack t ev rec ->
evaluate(child_catch,s)=(None,t) ->pop_catch_effect s t ev rec.
Proof.
intros Ms Fr Lo Gap Stack Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).

destruct(exception_frame_keys en u ev rec err rv [strlit "ev"] ltac:(vm_compute;reflexivity) Ms E A C Fr Gap eq_refl Body)as(_ & Keep).

destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
refine(conj D(conj _(conj Words(conj Keep _)))).
- intros low (hp & Ptr & Bound);exists hp;split;[|exact Bound].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
rewrite Keys by(cbn;auto);exact Ptr.
- intros bs tx msg fence first owns Rt.
exact(runtime_tables_heap_frame s (set_locals(locals s)u) _ _ _ _ _ _ Rt D Byte Keys (fun a B=>Words a ltac:(lia))).
Qed.

Lemma pop_catch_frame {F}(x y:state 64 F) ev rec:
state_frame y=state_frame x ->pop_catch_effect x y ev rec.
Proof.
intros Eq;refine(conj(f_equal (@memaddrs 64 F) Eq)(conj _(conj _(conj _ _)))).
- now rewrite(f_equal (@globals 64 F) Eq:globals y=globals x).
- now rewrite(f_equal (@memory 64 F) Eq:memory y=memory x).
- now rewrite(f_equal (@memory 64 F) Eq:memory y=memory x).
- intros;apply preserve_reservations_frame;exact Eq.
Qed.

Lemma pop_catch_join {F}(x y z:state 64 F) ev rec:
pop_catch_effect x y ev rec ->pop_catch_effect y z ev rec ->pop_catch_effect x z ev rec.
Proof.
intros(D & G & W & H & R)(D' & G' & W' & H' & R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj
(fun a B=>eq_trans (W' a B)(W a B))(conj(fun a B=>eq_trans (H' a B)(H a B)) _)))).
intros bs tx msg fence first;apply(preserve_reservations_trans x y z);auto.
Qed.

Lemma pop_suffix_effect {F}(z y:state 64 F) ev rec:
mapped z ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack y ev rec ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
pop_catch_effect z y ev rec.
Proof.
intros M Fr Low Gap St [Eq|(h & u & H & Run & Y)].
- exact(pop_catch_frame z y ev rec Eq).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(Su:startup_stack u ev rec)by(change(startup_stack(state_frame u)ev rec);now rewrite <-Y).
exact(pop_catch_join z h y ev rec (pop_catch_frame z h ev rec H)
(pop_catch_join h u y ev rec (catch_effect h u ev rec Mh Fr Low Gap Su Run)
(pop_catch_frame u y ev rec Y))).
Qed.
End Qz2fc6.

Module Qz2fc7.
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

Import Qz182f Qz1b10 Qzde Qz2fc6 Qz3ab Qz170f Qz1828 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A parent header can be below the frame, or at one of two slots.
   Unlike handler_outside this excludes the program counter word. *)
Definition pop_word (ev rec a:word 64):=
w2n a+8<=scratchStart \/
(w2n rec+104<=w2n a /\w2n a<w2n ev /\scratchStart<=w2n a) \/
a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.

Definition pop_tail {F}(s t:state 64 F) ev rec:=
memaddrs t=memaddrs s /\
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) /\
(forall a,pop_word ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.

Lemma catch_tail {F}(s t:state 64 F) ev rec:
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
pop_catch_effect s t ev rec ->pop_tail s t ev rec.
Proof.
intros Fr Low Gap (D & G & Heap & Keep & R).
refine(conj D(conj G(conj _ R))).
intros a [B|H];[apply Heap;lia|exact(Keep a (proj1(proj2(anc_active_cell ev rec a Fr Low Gap H))))].
Qed.

Lemma pop_tail_join {F}(x y z:state 64 F) ev rec:
pop_tail x y ev rec ->pop_tail y z ev rec ->pop_tail x z ev rec.
Proof.
intros(D & G & W & R)(D' & G' & W' & R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj
(fun a B=>eq_trans (W' a B)(W a B)) _))).
intros bs tx msg fence first;apply(preserve_reservations_trans x y z);auto.
Qed.

Lemma pop_tail_keys {F}(s t:state 64 F) ev rec:
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,pop_word ev rec a ->memory t a=memory s a) ->pop_tail s t ev rec.
Proof.
intros D B K W;refine(conj D(conj _(conj W _))).
- intros low (hp & Ptr & Bound);exists hp;split;[rewrite K by(now left);exact Ptr|exact Bound].
- intros bs tx msg fence first owns Rt.
exact(runtime_tables_heap_frame s t _ _ _ _ _ _ Rt D B K (fun a A=>W a(or_introl A))).
Qed.
End Qz2fc7.

Module Qz2fc8.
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
Import Qz182f Qz1b08 Qzd4 Qz492 Qz713 Qz131b Qz4a Qzde Qz131e Qz131f Qz1376 Qz8b1 Qz18 Qz1326 Qz15b0 Qz1327 Qz2fc4 Qz2fc7 Qz3ab Qz1377 Qz5 Qz670 Qz159 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

(* Only words that already fit below the incoming heap cursor are protected. *)
Definition pop_alloc {F}(s t:state 64 F) ev rec:=
memaddrs t=memaddrs s /\
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) /\
(forall a,pop_word ev rec a ->
(allocated_through (w2n a+8)(globals s) \/ scratchStart<=w2n a) ->
memory t a=memory s a) /\
forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.

Lemma fixed_pop_alloc {F}(s t:state 64 F) ev rec:
pop_tail s t ev rec ->pop_alloc s t ev rec.
Proof. intros(D & G & W & P);exact(conj D(conj G(conj(fun a A _=>W a A)P))). Qed.




Lemma pop_field_apart ev rec a i:
frame_record ev ->pop_word ev rec a ->i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w.
Proof.
intros (Lo & Hi & _) Q I A B E;subst a;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct Q as[Small|[(_ & Small & _)|[Eq|Eq]]].
- rewrite Off in Small by lia;lia.
- rewrite Off in Small by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
Qed.

Lemma pop_failed_accounting {F}(s t:state 64 F) ev rec r:
code s=guest_table ->active_child s ev ->frame_record ev ->
evaluate(failed_accounting,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros C Ev Fr Run;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(pop_tail_keys s t ev rec D B (fun k _=>failed_accounting_key s t r k C Run) _).
intros a A;apply(failed_accounting_frame s t ev r C Ev Run).
intros i I;apply(pop_field_apart ev rec a i Fr A);cbn in I;lia.
Qed.

Lemma pop_message_data {F}(s t:state 64 F) ev rec hp empty:
mapped s ->frame_record ev ->active_child s ev ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s ev 216=panSem.Word(n2w 0) ->
evaluate(message_set_retdata,s)=(None,t) ->pop_alloc s t ev rec.
Proof.
intros M Fr Ev Ptr Hi Emp Zero Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Away:forall a,pop_word ev rec a ->forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply(pop_field_apart ev rec a j Fr A);cbn in J;lia. }
destruct(returned_message_retdata_length s t M Run)as(len & N & Bound).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty(proj1 M) N Ev Emp Run)as(Gl & Keep).
apply fixed_pop_alloc;apply(pop_tail_keys s t ev rec D B);[intros;now rewrite Gl|intros a A;exact(Keep a(Away a A))].
- pose proof Fr as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof(retdata_parent_read s ev 216(n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n len).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n len)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n len),Z;reflexivity|lia]. }
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(fresh_message_retdata s t ev hp len(n2w 0)(proj1 M) Ev Ptr Hi Lo
ltac:(change(dimword 64)with 18446744073709551616;lia) N Cap Pos Fit Run)
as(Keys & Span & _ & _ & _ & Keep).
change(w2n heap_limit)with scratchStart in Span.
assert(Stop:heap_ptr_at t (grown_retdata_heap hp len))by(unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity).
refine(conj D(conj _(conj _ _))).
+ intros l (h & Ph & Lim);unfold heap_ptr_at in Ptr;rewrite Ptr in Ph;injection Ph as <-.
exists(grown_retdata_heap hp len);split;[exact Stop|change(w2n heap_limit)with scratchStart;lia].
+ intros a A H;refine(Keep a _ (Away a A)).
destruct H as[(h & Ph & Lim)|High];[left|right;lia].
unfold heap_ptr_at in Ptr;rewrite Ptr in Ph;injection Ph as <-;lia.
+ intros bs tx msg fence first owns Rt.
refine(reserved_tables_across_older_frame s t _ _ _ _ _ hp _ owns Rt Ptr Stop _ _ _ _ D B _).
* unfold grown_retdata_heap,heap_next;apply aligned_align.
* change(w2n heap_limit)with scratchStart;lia.
* now rewrite Keys,FLOOKUP_UPDATE.
* now rewrite Keys,FLOOKUP_UPDATE.
* intros a A;apply Keep;[now left|apply Away;left;lia].
Qed.

Lemma pop_alloc_span {F}(x s t:state 64 F) parent prev rest hp:
frame_record parent ->full_packet s parent prev ->heap_ptr_at s hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment x p b len ->
forall a,contained_word b len a ->allocated_through(w2n a+8)(globals s)) ->
pop_alloc s t parent prev ->pop_span x s t parent rest.
Proof.
intros Fr Full Ptr Limit Older (D & Grow & Keep & _).
refine(conj D(conj Grow(conj _ _))).
- intros a A.
destruct(active_cell_shape_hp s parent prev hp a(full_pair s parent prev Full)Fr Ptr A)as[H|H].
+ apply Keep;[left;lia|left].
exists hp;split;[exact Ptr|change(w2n heap_limit)with scratchStart;lia].
+ refine(Keep a (or_intror H)(or_intror _)).
pose proof Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
destruct H as[(_ & _ & S)|[->| ->]];[exact S| |];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros p r Old b len Part a Cell.
pose proof(Older p r Old b len Part a Cell)as Fit.
apply Keep;[left|now left].
destruct Fit as(h & _ & L & B);change(w2n h<=scratchStart)in B;lia.
Qed.
End Qz2fc8.

Module Qz2fc9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.
Import SourceSemantics.
Import Qz18d Qz1372 Qze6b Qz182f Qz29b9 Qz29c6 Qzd4 Qzde Qz1376 Qz7 Qz18 Qz4b7 Qz136c Qz188c Qz10 Qz197f Qz1894 Qze93 Qz81 Qz2fc8 Qz2fc4 Qz71b Qz1377 Qz165f Qze66 Qz1828 Qz5 Qz670 Qzc Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Lemma pop_result_push (s t:S) args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
globals t=globals s /\
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Proof.
intros M Fr St Fit (l & Slot & Place) Full Run Flow.
destruct(discard_push_slots s t args ev rec r M Fr St Fit Run Flow)as(-> & G & _).
split;[exact G|].
destruct St as(Ev & Cur & Empty & base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest).
unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(source_work_total statement_steps(discard "stack_push" args)s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & j & A & L & Body & _ & -> & _).
assert(Enter:Qz81.entry_call s(strlit "stack_push")args body ls sh)
by(exists vs;exact(conj A(conj L(normal_call_has_clock _ _ _ _ _ Run)))).
destruct(stack_push_entry_width s args body ls sh (proj1 M) Enter)as(-> & Width).
pose proof(returning_stack_push_frame (set_locals ls(dec_clock s)) z ev base cap sp rv M Fr Ev B Sp Cap
(proj1 Fit)(proj2 Fit) ltac:(pose proof(w2n_lt ev);lia) Width Body)as Keep.
pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
pose proof(full_pair s ev rec Full)as Pair.
split.
- intros a Own;apply Keep.
+ assert(Apart:(forall q,gas_cell s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as <-;exact Bound. }
destruct(bank_misses_packet s ev rec base (w2n cap) hp Pair Fr H Low Gap Apart a Own);unfold outside_interval;lia.
+ destruct(active_cell_classify s ev rec hp a Pair Fr H Own)as[Below|(_ & Away)];[|apply Away;cbn;auto].
apply(pop_field_apart ev rec a 16 Fr (or_introl Below));lia.
- intros a A0;apply Keep;[unfold outside_interval;lia|apply(pop_field_apart ev rec a 16 Fr (or_introl A0));lia].
Qed.

Lemma pop_push_suffix (x s u t:S) args ev rec rest r:
mapped u ->frame_record ev ->startup_stack u ev rec ->
parent_push_fits u ev ->return_log u ev rec ->full_packet s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,relocated_segment x p b len ->w2n b+len<=scratchStart) ->
pop_span x s u ev rest ->
evaluate(discard "stack_push" args,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory u a) /\
pop_span x s t ev rest /\forall bs tx msg fence first,preserves_reservations u t bs tx msg fence first.
Proof.
intros M Fr St Fit Log P Old (D & Grow & W & Park) Run Flow.
pose proof(full_packet_frame s u ev rec P D Grow W)as Pu.
destruct(pop_result_push u t args ev rec r M Fr St Fit Log Pu Run Flow)as(G & Words & Heap).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
split;[exact Heap|].
split.
- refine(conj(eq_trans Dt D)(conj _(conj _ _))).
+ now rewrite G.
+ intros q Q;refine(eq_trans(Words q _)(W q Q)).
refine(owned_cell_transfer u s ev rec q Pu _ Q).
intros b B;symmetry;exact(W b (owned_cell_transfer s u ev rec b P W B)).
+ intros p q I b len L a A;rewrite Heap;[exact(Park p q I b len L a A)|].
specialize(Old p q I b len L);unfold contained_word in A;lia.
- intros bs tx msg fence first owns Rt.
refine(runtime_tables_heap_frame u t _ _ _ _ _ _ Rt Dt Bt _ Heap);now rewrite G.
Qed.
End Qz2fc9.

Module Qz2fca.
Import Qz4f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.
Import SourceSemantics.
Import Qz182f Qz29c6 Qz29c7 Qzd4 Qz492 Qz131b Qz2b4 Qzde Qz1376 Qzfd4 Qz7 Qzfc8 Qz18 Qz716 Qz494 Qz48c Qz1b6b Qze93 Qz2fc8 Qz2fc9 Qz2fc4 Qz3ab Qz71b Qz1377 Qz5 Qz670 Qz3b9 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

Definition pop_older (x s:S) (rest:list(word 64*word 64)):=
forall p r,List.In(p,r)rest ->forall b len,relocated_segment x p b len ->
forall a,contained_word b len a ->allocated_through(w2n a+8)(globals s).

Theorem pop_message_result (x s t:S) p ev rec rest r hp:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->gas_cell s ev 216=panSem.Word(n2w 0) ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->
pop_older x s rest ->
(forall p0 q,List.In(p0,q)rest ->forall b len,relocated_segment x p0 b len ->w2n b+len<=scratchStart) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
pop_span x s t ev rest /\forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.
Proof.
intros Which M Fr Low Gap St Ptr Hi Zero Fit Log Full Old Bound Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Which as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r
ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto)
(proj1 M) Run Flow)as(u & Data & Push).
pose proof St as(Ev & Cur & (empty & Emp) & Pl).
pose proof(pop_message_data s u ev rec hp empty M Fr Ev Ptr Hi Emp Zero Data)as Alloc.
pose proof(pop_alloc_span x s u ev rec rest hp Fr Full Ptr Hi Old Alloc)as Span.
pose proof(retdata_parent_words_room s u ev rec hp empty M Ev Fr (or_introl Zero) Ptr Hi Low Gap Emp Data)as W.
pose proof(pre_keys message_set_retdata s u None (proj1 M) ltac:(cbn;tauto) Data)as K.
pose proof(kept_startup s u ev rec St W K)as Su.
assert(Fu:parent_push_fits u ev).
{ unfold parent_push_fits,cell_nat,gas_cell in *;rewrite !W by(unfold hcell,comp_cell;tauto);exact Fit. }
assert(Lu:return_log u ev rec).
{ refine(log_slots s u ev rec _ Log);intros i [->|[->| ->]];unfold gas_cell.
- apply W;unfold hcell,comp_cell;tauto.
- apply(proj1(proj2(proj2 Alloc)));[right;right;now left|right].
rewrite frame_offset by (first[exact Fr|lia]);pose proof(proj1 Fr);lia.
- apply W;unfold hcell,comp_cell;tauto. }
assert(Args:exists args,message_result_push p=discard "stack_push" args).
{ destruct Which as[->| ->];[exists [message_flag_argument 0]|exists [message_flag_argument 1]];reflexivity. }
destruct Args as(args & Eq);rewrite Eq in Push.
destruct(pop_push_suffix x s u t args ev rec rest r (mapped_preserved _ _ _ _ Data M)
Fr Su Fu Lu Full Bound Span Push Flow)as(Heap & End & Pass).
split.
- intros a A;rewrite Heap by lia;apply(proj1(proj2(proj2 Alloc)));[left;lia|left].
exists hp;split;[exact Ptr|change(w2n heap_limit)with scratchStart;lia].
- split;[exact End|intros bs tx msg fence first;apply(preserve_reservations_trans s u t);[exact(proj2(proj2(proj2 Alloc)) _ _ _ _ _)|apply Pass]].

Qed.
End Qz2fca.

Module Qz2fcb.
Import Qz4a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.
Import SourceSemantics.
Import Qz21bc Qz29c6 Qz29c7 Qzd4 Qz492 Qz131b Qzde Qz1376 Qz18 Qz48c Qz1b6b Qz197f Qze93 Qz2fc8 Qz2fca Qz2fc4 Qz71b Qz1377 Qz5 Qz670 Qz3b9 Qz134d Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

(* The reference for the older segments stays fixed across a merge. *)
Lemma anchored_span_join (x s u v:S) ev rec rest:
full_packet s ev rec ->pop_span x s u ev rest ->pop_span x u v ev rest ->
pop_span x s v ev rest.
Proof.
intros P (D & Grow & Keep & Park) (Dz & Gz & Kz & Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite <- (Keep q Q);apply Kz.
refine(owned_cell_transfer u s ev rec q (full_packet_frame s u ev rec P D Grow Keep) _ Q).
intros b B;symmetry;exact(Keep b (owned_cell_transfer s u ev rec b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite (Z p r Old b len Part q Cell);exact(Park p r Old b len Part q Cell).
Qed.

Definition pop_ready (s:S) ev rec:=
startup_stack s ev rec /\parent_push_fits s ev /\return_log s ev rec /\
gas_cell s ev 216=panSem.Word(n2w 0).

Lemma pop_ready_frame (s t:S) ev rec:
pop_ready s ev rec ->keys_kept s t ->parent_fields s t ev ->
gas_cell t ev 88=gas_cell s ev 88 ->pop_ready t ev rec.
Proof.
intros (St & Fit & Log & Zero) Keys F L.
assert(K:forall i,i=8 \/i=16 \/i=88 \/i=216 \/i=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;destruct(N.eq_dec i 88)as[->|N88];[exact L|apply F;unfold success_parent_fields;cbn;lia]. }
refine(conj(kept_startup s t ev rec St (words_of_fields _ _ _ F) Keys)(conj _(conj _ _))).
- unfold parent_push_fits,cell_nat in *;rewrite !K by tauto;exact Fit.
- refine(log_slots s t ev rec _ Log);intros;apply K;tauto.
- rewrite K by tauto;exact Zero.
Qed.

Theorem pop_failed_arm (s t:S) child ev rec rest r hp bs tx msg fence first:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->pop_ready s ev rec ->full_packet s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,relocated_segment s p b len ->w2n b+len<=w2n hp) ->
w2n msg+176<=w2n hp ->
(forall a,evaluate(rollback_child_call,s)=(None,a) ->
gas_cell a msg 32=gas_cell s msg 32 /\
(forall p,scratchStart<=w2n p ->memory a p=memory s p) /\
pop_span s s a ev rest /\preserves_regions s a bs tx msg fence first) ->
evaluate(failed_message_arm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
gas_cell t msg 32=gas_cell s msg 32 /\pop_paths s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Older MsgEnd Rollback Run Flow.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
destruct(Rollback a Roll)as(Target & High & Span & Pass).
assert(H:forall i,i<=232 ->gas_cell a ev i=gas_cell s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:pop_ready a ev rec).
{ refine(pop_ready_frame s a ev rec Ready (pre_keys _ _ _ _ (proj1 M) (or_introl eq_refl) Roll) _ (H 88 ltac:(lia))).
intros i I;apply H;unfold success_parent_fields in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:pop_ready c ev rec).
{ refine(pop_ready_frame a c ev rec Ra (fun k _=>failed_accounting_key a c None k(proj1 Ma) Account)
(accounting_parent_fields a c ev None (proj1 Ma) Ev Fr Account) _).
apply(failed_accounting_frame a c ev None(proj1 Ma) Ev Account).
intros j J;apply field_apart;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:heap_ptr_at a hp)by(unfold heap_ptr_at;rewrite(fail_heap rollback_child_call s a None (proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(failed_accounting_key a c None _ (proj1 Ma)Account);exact Pa).
assert(Old:forall u:S,heap_ptr_at u hp ->pop_older s u rest).
{ intros u U p q I d len L w Cell;exists hp;split;[exact U|].
specialize(Older p q I d len L);unfold contained_word in Cell;change(w2n heap_limit)with scratchStart;lia. }
pose proof Span as(D & G & W & _).
pose proof(full_packet_frame s a ev rec Full D G W)as Fa.
pose proof(pop_failed_accounting a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(pop_alloc_span s a c ev rec rest hp Fr Fa Pa Hi (Old a Pa)(fixed_pop_alloc a c ev rec Tail))as Ac.
pose proof(anchored_span_join s s a c ev rec rest Full Span Ac)as Sc.
pose proof Sc as(Dc & Gc & Wc & _).
pose proof(full_packet_frame s c ev rec Full Dc Gc Wc)as Fc.
destruct Rc as(St & Fit & Log & Zero).
assert(Bound:forall p q,List.In(p,q)rest ->forall d len,relocated_segment s p d len ->w2n d+len<=scratchStart)
by(intros p q I d len L;specialize(Older p q I d len L);lia).
destruct(pop_message_result s c t failed_message_result ev rec rest r hp (or_introl eq_refl)
(mapped_preserved _ _ _ _ Account Ma) Fr Low Gap St Pc Hi Zero Fit Log Fc (Old c Pc) Bound End Flow)as(Heap & Ct & Last).
split.
{ rewrite <-Target;unfold gas_cell.
assert(FitA:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite Heap by assumption;apply(proj1(proj2(proj2 Tail)));left;lia. }
left;split;[exact(anchored_span_join s s c t ev rec rest Full Sc Ct)|].
intros owns Rt;destruct(Pass owns Rt)as(more & Ra0 & Sub).
exists more;exact(conj(Last bs tx msg fence first more (proj2(proj2(proj2 Tail)) bs tx msg fence first more Ra0))Sub).
Qed.
End Qz2fcb.

Module Qz2fcc.
Import Qzd4.
Import Qz4a.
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
Import Qz182f Qz1b08 Qz1343 Qz1340 Qz1ea2 Qzf0c Qz48b Qz3 Qz1 Qzf18 Qzde Qz1376 Qz18 Qz48c Qz1b41 Qz10 Qz1b6b Qz2fcb Qz2fc4 Qz1377 Qz1828 Qzf0d Qz5 Qz670 Qzc Qz159 Qz1336.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Import ListNotations.

(* Rejoin an arbitrary reservation with the three roots read by rollback.
   No builder layout is needed for either the snapshot or truncate case. *)
Lemma pop_rollback_words {F}(s t:state 64 F) child bs tx msg fence first (owns:word 64->N->Prop):
mapped s ->has_word s(strlit "child")child ->frame_record child ->
rollback_ready s child ->child_message_links s child msg ->
runtime_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(rollback_child_call,s)=(None,t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Ch Fr Ready Links Rt Bs Tx Msg Call.
destruct Ready as[(A & B)|(bound & account & storage & Access & _)].
- destruct(source_work_total statement_steps rollback_child_call s)as(k & Debit).
destruct(unchanged_child_rollback_call s t child k M Ch A B Call Debit)as(_ & Mem & Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
exact(conj(runtime_tables_heap_frame s t _ _ _ _ _ _ Rt D Byte(fun k _=>Keys k)(fun a _=>Mem a))
(conj(fun b len a _ _=>Mem a)(fun a _=>Mem a))).
- pose proof Rt as(hp & old & fresh & warm & _ & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _).
destruct(rollback_warm_members s hp bound child msg old fresh warm account storage owns W Group Access Links)as(_ & AR & SR).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).

destruct(owned_access_rollback en last bs tx msg fence first owns child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(runtime_tables_heap_frame s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
Bs Tx Msg Body Debit)as(_ & Post & Keep & Write & _).
split.
+ refine(runtime_tables_heap_frame last (set_locals(locals s)last) _ _ _ _ _ _ Post eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl)).
+ split;[exact Keep|].
intros a High;apply Write;intros [A|A];change(w2n hp<=scratchStart)in Hi.
* pose proof(truncate_cells_below _ _ _ AR a A);lia.
* pose proof(truncate_cells_below _ _ _ SR a A);lia.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_owned (s:S) ev rec (rest:list(word 64*word 64)) bs tx msg fence first:=
exists owns,runtime_tables_owning s bs tx msg fence first owns /\
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
forall p r,List.In(p,r)((ev,rec)::rest) ->forall b len,relocated_segment s p b len ->owns b len.

Theorem failed_pop_owned (s t:S) child ev rec rest r hp bs tx msg fence first:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->pop_ready s ev rec ->full_packet s ev rec ->
has_word s(strlit "child")child ->frame_record child ->
rollback_ready s child ->child_message_links s child msg ->
pop_owned s ev rec rest bs tx msg fence first ->
evaluate(failed_message_arm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
gas_cell t msg 32=gas_cell s msg 32 /\pop_paths s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Ch Fc Rdy Links (owns & Rt & Bs & Tx & Msg & Older) Run Flow.
pose proof Rt as(h0 & _ & _ & _ & H0 & _ & _ & _ & _ & FM & MF & FH & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-.
refine(pop_failed_arm s t child ev rec rest r hp bs tx msg fence first M Fr Low Gap Ptr Hi Ready Full _ ltac:(lia) _ Run Flow).
- intros p q I b len L.
pose proof Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(proj2(proj2(Bounds b len(Older p q (or_intror I)b len L)))).
- intros a Call.
destruct(pop_rollback_words s a child bs tx msg fence first owns M Ch Fc Rdy Links Rt Bs Tx Msg Call)
as(_ & Keep & High).
split.
{ unfold gas_cell;apply(Keep fence (w2n first-w2n fence) _ Msg).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact High|split].
+ refine(conj(proj1(evaluate_invariants _ _ _ _ Call))(conj _(conj _ _))).
* intros l(h & H & B);exists h;rewrite(fail_heap rollback_child_call s a None (proj1 M)(or_introl eq_refl)Call);auto.
* intros w W;pose proof(full_pair s ev rec Full)as Pair.
destruct(active_cell_shape_hp s ev rec hp w Pair Fr Ptr W)as[Old|[Band|[->| ->]]].
-- destruct(packet_heap_reserved s ev rec hp w Pair Fr Ptr W Old)as(b & len & Seg & Cell).
exact(Keep b len w (Older ev rec(or_introl eq_refl)b len Seg)Cell).
-- apply High;lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
* intros p q I b len L w Cell;exact(Keep b len w(Older p q(or_intror I)b len L)Cell).
+ intros X RX;pose proof(join_reservations s bs tx msg fence first owns X Rt RX)as Both.
destruct(pop_rollback_words s a child bs tx msg fence first _ M Ch Fc Rdy Links Both
(or_introl Bs)(or_introl Tx)(or_introl Msg)Call)as(Post & _).
exact(ex_intro _ _ (conj Post(fun b len (I:X b len)=>or_intror I))).
Qed.
End Qz2fcc.

Module Qz2fcd.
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
Import Qz182f Qz1f47 Qz184b Qz253d Qzd4 Qz4a Qzde Qz1376 Qz3d1 Qz487 Qz54 Qz248c Qz2fc0 Qz2fc5 Qz2fcc Qz2fbf Qz2488 Qz1981 Qz1377 Qzf0d Qz5 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition pop_resources {F}(s:state 64 F) parent prev rest bs tx msg fence first:=
reserved_chain s bs tx msg fence first ((parent,prev)::rest) /\
reserved_log s bs tx msg fence first parent.

Definition pop_roots {F}(s:state 64 F) bs tx msg fence first:=
exists owns,runtime_tables_owning s bs tx msg fence first owns /\
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence).

Lemma parked_resources (s u:T) child rec parent prev rest bs tx msg fence first:
current_chain s child rec ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
(forall p q,List.In(p,q)((parent,prev)::rest) ->frame_record p) ->
tail_full s ((parent,prev)::rest) ->
epilogue_protected s u ->pop_transfer s u parent prev rest bs tx msg fence first ->
pop_resources u parent prev rest bs tx msg fence first.
Proof.
intros C Floor Own Frames Pack (High & _) (Full & (D & Grow & W & _) & Pass & _).
pose proof(full_packet_frame s u parent prev Full D Grow W)as Next.
destruct(pop_merge_inputs s u child rec parent prev rest bs tx msg fence first C Floor Own
(Frames parent prev(or_introl eq_refl)) Next (owned_pop_headers s u parent prev Full W) Pass)as(_ & Logs).
split;[|exact Logs].
destruct Own as(owns & Rt & Seg);destruct(Pass owns Rt)as(more & Ru & Sub).
exists more;split;[exact Ru|].
intros p q I b len L.
destruct(Frames p q I)as(P & Roof & _).
destruct(Pack p q I)as(tab & k & n & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof;change(w2n heap_limit)with scratchStart in High.
assert(Back:relocated_segment s p b len).
{ refine(relocated_back_five s u p tab b len Pub _ _ L).
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i [<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt p);lia);lia. }
exact(conj(Sub b len(Seg child rec _ C p q (or_intror I) b len (or_introl Back)))
(Floor child rec _ C p q (or_intror I) b len (or_introl Back))).
Qed.

Lemma switched_resources (en x:T) parent prev rest bs tx msg fence first:
state_frame x=state_frame(switch_parent en parent prev) ->
pop_resources en parent prev rest bs tx msg fence first ->
pop_resources x parent prev rest bs tx msg fence first /\
(pop_roots en bs tx msg fence first ->pop_owned x parent prev rest bs tx msg fence first).
Proof.
intros Eq ((owns & R & Seg) & Log).
assert(Pass:preserves_reservations en x bs tx msg fence first).
{ apply(preserve_reservations_trans en (switch_parent en parent prev) x).
- exact(proj1(switch_keeps_reservations en parent prev bs tx msg fence first)).
- exact(preserve_reservations_frame _ _ _ _ _ _ _ Eq). }
assert(Mem:memory x=memory en)by exact(f_equal memory Eq).
assert(Chain:reserved_chain x bs tx msg fence first((parent,prev)::rest)).
{ exists owns;split;[exact(Pass owns R)|].
unfold relocated_segment,gas_cell;rewrite Mem;exact Seg. }
split.
- split;[exact Chain|].
unfold reserved_log,gas_cell;rewrite Mem.
intros l data cap Slot Data Size Small Low.
destruct(Log l data cap Slot Data Size Small Low)as(Above & Q & Rq & A).
split;[exact Above|exists Q;exact(conj(Pass Q Rq)A)].
- intros(X & Rx & Bs & Tx & Msg).
destruct Chain as(Q & Rq & A).
exists(fun b n=>X b n \/Q b n).
refine(conj(join_reservations x bs tx msg fence first X Q (Pass X Rx) Rq)
(conj(or_introl Bs)(conj(or_introl Tx)(conj(or_introl Msg)_)))).
intros p q I b len L;right;exact(proj1(A p q I b len L)).
Qed.
End Qz2fcd.

Module Qz2fce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters SourceSemantics.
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
Import Qzddb Qzdef Qzdf0.
Import Qzdf1.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.

Import Qz1282.
Import Qzd71 Qzefe.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.

Import Qz129f Qz129d Qz1e07 Qz1281 Qz1393.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.

Import Qz15c8 Qz22e9 Qz22e7.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma older_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder ->
forall hp stop,heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group (_ & _ & _ & _ & _ & _ & _ & _ & G1 & G2 & _) hp stop H P Le Dom Byte Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite G1 in B;injection B as <-;rewrite G2 in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(warmed_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(warmed_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
Theorem admission_witness_links input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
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
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
(caller_table_links en ->caller_table_links last).
Proof.
intros D start At Nib NB SB NF SF EF U P (G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Run Cut.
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
apply(older_caller_links en last bs pl rows n bo arr tx log builder G Group hp next (proj1 Dir)(proj1 Out) Grow Dom Byte).
intros h0 x Ph;unfold heap_ptr_at in Ph;rewrite(proj1 Dir)in Ph;injection Ph as <-;exact(Old x).
Qed.
Import Qz17c Qz3 Qz8e8 Qzab6 Qz6ad.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem admission_optional_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(admission_optional_links bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
destruct(admission_witness_links input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End Qz2fce.

Module Qz2fcf.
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

Import extra.
Import panLang.
Import Qz15c8 Qz1194 Qzab5 Qzbfc Qzddd Qz109b Qz450 Qz3 Qz906 Qz1c6 Qz1c3 Qz64.
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz2fce Qz22e9 Qz22e7.
Theorem admission_account_links input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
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
destruct(admission_optional_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce (caller_table_links_frame s en eq_refl Links) Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
pose proof(caller_table_links_frame z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links mid).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb LbLinks))].
assert(E:reached Qz1e.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E) Group Cb Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)as(Gm & Cm).
split;[exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top (proj1 Span) Dom Byte (fun a _ H=>Keep a H))|split;[exact Cm|]].

refine(older_caller_links b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Gm hp top Hp Top
(proj1 Span) Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold heap_ptr_at in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Keep x Hx). }
destruct Transition as(Lm & Cm & W);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
exact(conj Lt(conj Ct(caller_table_links_frame mid t Result W))).
Qed.
End Qz2fcf.

Module Qz2fd0.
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
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Definition checked_account_tail := match first_sender_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example account_binding_shape:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example account_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1de9 Qz1dec Qz2d9f.

Import Qz1c7 Qz2fcf Qz22e9 Qz22e7 Qz55 Qz129d Qz129f Qz1281 Qzebc.
Lemma caller_table_links_data {F}(s t:state 64 F):
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
caller_table_links s ->caller_table_links t.
Proof.
intros Data Dom Byte Links bs tx B T.
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as G.
rewrite G in B,T;destruct(Links bs tx B T)as(Fl & Fields & hp & r & H & (D & Cell) & R & W).
split;[apply(transaction_field_floor_frame s t tx Fl);intros;unfold gas_cell;now rewrite Mem|split].
- intros spec I;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Fields spec I)).
- exists hp,r;split;[unfold heap_ptr_at;now rewrite G|].
split;[split;[now rewrite Dom|unfold gas_cell;now rewrite Mem]|exact(conj(truncate_row_data s t hp r Mem Dom Byte R)W)].
Qed.
Theorem admission_sender_linked_tail input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
has_word s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows s tx h ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links s ->exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word next(strlit "sender")key /\sender_read_before_edit next tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\caller_table_links next.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct account_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite account_binding_shape in Sub,Seen.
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
ltac:(rewrite(Qze50.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qze50.reached_byte_order _ _ _ _ At))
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
(Qze50.reached_byte_order _ _ _ _ Seen) Links). }
destruct(admission_account_links input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|exact(caller_table_links_frame mid q eq_refl Keep)].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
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
Import extra.
Import alist.
Import Qzd65 Qz662 Qz21de Qz25c7 Qz25b9 Qz184b Qz252e Qz3 Qz1 Qz19d2 Qz1386 Qz41a Qz18 Qz2ac Qz81 Qz54 Qz2347 Qz1ee4 Qz165b Qze97 Qz5 Qz670 Qz1e85 Qz22e7 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Use the live message rows, without requiring the beacon catalog. *)
Lemma publication_hash {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret:
let Tables:=fun u:state 64 F=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Tables s ->caller_table_links s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\Tables en /\caller_table_links en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_words s en bs tx msg fence first /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros Tables M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(runtime_message_band s en bs pl rows n bo arr tx log builder msg fence first hp next
R H Top Align ltac:(lia) Bs Ts D B Above)as Re.
pose proof(payment_links_window s en bs tx msg fence first hp next
(message_table_regions bs pl rows n bo arr tx log builder fence first) hp 0 (w2n bs)
R H Top ltac:(lia) ltac:(left;lia) (or_intror eq_refl) Bs Ts D B (N.le_refl _)
(or_intror(message_prefix_region bs pl rows n bo arr tx log builder fence first))
(fun a L U _=>Above a L U) Links)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
R Re H Top Align Span Gl D B Above)as(P & C & Ext).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj (setter_words_heap s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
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
Import extra.
Import alist.
Import Qzd65 Qz22e9 Qz662 Qz21de Qz25b9 Qz2345 Qz182f Qz184b Qz252d Qz25c9 Qz252e Qzd4 Qz3 Qz1 Qz1386 Qz41a Qz18 Qz2ac Qz81 Qz8b8 Qz54 Qz2348 Qz2fd1 Qz1659 Qze3 Qze97 Qz5 Qz670 Qz1e85 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Publish.
Context {F:Type}(bs tx msg fence first:word 64).
Definition publication_effect (s t:state 64 F):Prop:=
caller_table_links t /\setter_protected s t /\preserves_reservations s t bs tx msg fence first /\
setter_words s t bs tx msg fence first /\call_records s t tx msg.

Definition publication_progress (s t:state 64 F) hash:Prop:=
publication_effect s t /\hash_reservations s t bs tx msg fence first hash.

Lemma publication_next (s x y:state 64 F) hash:
publication_progress s x hash ->publication_effect x y ->publication_progress s y hash.
Proof.
intros((_ & H & P & W & C) & Hash)(L & H' & P' & W' & C').
split;[|intros owns T;exact(P' _ (Hash owns T))].
exact(conj L(conj(setter_protected_trans s x y H H')
(conj(preserve_reservations_trans s x y _ _ _ _ _ P P')
(conj(setter_words_trans s x y bs tx msg fence first P W W')
(call_records_trans s x y _ _ C C'))))).
Qed.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem publication_updates pl rows n bo arr log builder (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->publication_progress s x hash ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->publication_effect x y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->publication_progress s x hash ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->publication_effect x y) ->
publication_effect s t.
Proof.
intros M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(publication_hash s t bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret
M R Links Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & Ext & High & Preserved & Updates & Back).
assert(Initial:publication_progress s en hp).
{ split;[|exact Own].
refine(conj Le(conj(setter_full s en High)(conj _(conj Preserved C)))).
intros owns T;exact(runtime_table_restriction en bs tx msg fence first _ owns (fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>publication_progress s x hp).
assert(Current:forall x,I x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ intros x ((_ & _ & P & _) & _);exact(P (message_table_regions bs pl rows n bo arr tx log builder fence first) R). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as((L & _) & _).
apply(publication_next s x y hp Px).
refine(conj(caller_table_links_frame x y E L)(conj(setter_full x y(epilogue_frame x y E))
(conj(preserve_reservations_frame x y _ _ _ _ _ E)(conj _
(call_records_frame x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates Initial).
- intros x Px;destruct(Current x Px)as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
apply(publication_next s x y hp Px).
destruct(install_resources x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P & Rec & Rep).
refine(conj(payment_runtime_frame x y bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+ apply setter_full.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
* intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
* split;[exact D|intros low(q & Q & Bound)].
exists top;split;[exact T|rewrite(heap_fold x p q H Q)in Bound;lia].
+ apply(setter_words_heap x y bs tx msg fence first p (table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(publication_next s x y hp Px (Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(publication_next s x y hp Px (Account b x y v hp Which Site Mx Px (Inh key Key) Body Ty)). }
exact(proj1(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)).
Qed.
End Publish.
End Qz2fd2.

Module Qz2fd3.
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
Import Qzd65 Qz2fd0 Qz21de Qz21dd Qz182f Qz252d Qz252e Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qz18 Qz2ac Qz81 Qz54 Qz55 Qz2fd2 Qz1eb5 Qze97 Qz1828 Qz5 Qz22e7.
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

Section Commit.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@publication_effect F bs tx msg fence first.

Lemma publish_data (x y:state 64 F):
caller_table_links x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros L E D B.
assert(Gl:globals y=globals x)by exact(f_equal snd E).
assert(Mem:memory y=memory x)by exact(f_equal fst E).
refine(conj(caller_table_links_data x y E D B L)(conj _(conj _(conj _(conj _ (mark_links_data x y tx E D B)))))).
- intros sp _;split;[intros;now rewrite Mem|split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]]].
- intros owns R;exact(runtime_tables_heap_frame x y bs tx msg fence first owns R D B ltac:(intros;now rewrite Gl) ltac:(intros;now rewrite Mem)).
- intros X R b len O Lb a C;now rewrite Mem.
- unfold gas_cell;now rewrite Mem.
Qed.

Lemma publish_join (s x y:state 64 F):Step s x ->Step x y ->Step s y.
Proof.
intros(_ & H & P & W & C)(L & Hy & Py & Wy & Cy).
exact(conj L(conj(setter_protected_trans s x y H Hy)
(conj(preserve_reservations_trans s x y bs tx msg fence first P Py)
(conj(setter_words_trans s x y bs tx msg fence first P W Wy)(call_records_trans s x y tx msg C Cy))))).
Qed.

Theorem publication_commit (s t:state 64 F) key ret pl rows n bo arr log builder:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y) ->
Step s t.
Proof.
intros M R Links Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y).
assert(Lift:forall x,Step s x ->P x).
{ intros x Sx y E D B;exact(publish_join s x y Sx(publish_data x y (proj1 Sx) E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as Sx.
assert(Next:Step x y ->P(state_frame y)).
{ intros Sy;exact(Lift y(publish_join s x y Sx Sy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(_ & _ & Pass & _);destruct(Pass (message_table_regions bs pl rows n bo arr tx log builder fence first) R)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;exact(publish_data s y Links E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Commit.
End Qz2fd3.

Module Qz2fd4.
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
Import Qzd4 Qz3 Qz18 Qz2e13 Qz2ac Qz81 Qz8b8 Qz55 Qz2fd3 Qz2fd2 Qz5 Qz22e7.
Open Scope N_scope.
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Opaque evaluate guest_table guestAst.

Section Clear.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@publication_effect F bs tx msg fence first.
Definition clear_effect (s t:state 64 F):Prop:=
Step s t /\gas_cell t tx 32=gas_cell s tx 32.

Lemma clear_data (s x y:state 64 F):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
clear_effect s x ->clear_effect s y.
Proof.
intros D M B (X & Cell).
split;[exact(publish_join bs tx msg fence first s x y X
(publish_data bs tx msg fence first x y (proj1 X) D M B))|].
rewrite <-Cell;unfold gas_cell;now rewrite(f_equal fst D:memory y=memory x).
Qed.

Theorem publication_clear (s t:state 64 F) ret:
mapped s ->caller_table_links s ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
(forall b u v value,
(b=function_body guestFn_htab_set \/b=function_body guestFn_sk_make \/b=function_body guestFn_jdel) ->
reached clear_storage s b u ->mapped u ->clear_effect s u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->clock t<=clock v ->clear_effect u v) ->
clear_effect s t.
Proof.
intros M L Run Writer.
refine(observed_destroy_return s t (clear_effect s) ret M Run _ _ _ _).
- intros x y E;exact(clear_data s x y (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)).
- intros x y _;exact(clear_data s x y).
- intros b u v value Kind At Eval Prev.
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct(Writer b u v value Kind At (path_mapped _ _ _ _ M At) Prev Eval Time)as(Post & Cell).
exact(conj(publish_join bs tx msg fence first s u v (proj1 Prev) Post)(eq_trans Cell(proj2 Prev))).
- exact(conj(publish_data bs tx msg fence first s s L eq_refl eq_refl eq_refl)eq_refl).
Qed.
End Clear.
End Qz2fd4.

Module Qz2fd5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz22e9 Qz21de Qz21df Qz182f Qz252d Qz183a Qzd4 Qz3 Qz1b0b Qz2b5 Qz1 Qz1e6f Qz4a Qzd52 Qz18 Qz2ac Qz81 Qz54 Qzed2 Qz247d Qz2347 Qz2fd4 Qz2fd3 Qz1659 Qz1c2f Qze9a Qz11ab Qz16de Qze9f Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_delete_effect {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 32=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros M R Links (J & Cap) Before After Slot T K Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(runtime_jdel_prepares_table_delete_frame_named (function_body guestFn_jdel) s s t bs pl rows n bo arr tx log builder msg fence first tab key ret M R Before After J Cap T K(reached_root _ _)Run)
as[Early|(en & fin & rv & At & Ev & Ft & Pen & Te & _ & Fields & _ & hp & next & H & Hen & Aln & Span & BG & TG & _ & _ & De & Be & Jf)].
{ exact(conj(publish_data bs tx msg fence first s t Links Early Dom Byte)
(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Early))). }
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Pen as(h0 & _ & _ & _ & _ & _ & Lim & _ & TF & FM & Top & Fit & Bs & Ts & _).
assert(Se:gas_cell en tx 32=Word tab)by(rewrite Fields by lia;exact Slot).
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first hp next base log journal_bytes 0 R H Hen
(proj1 Span)(or_intror(conj Before After))(or_introl Own) BG TG De Be (N.le_0_l _)(or_introl eq_refl) _ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
destruct(proj1(proj2(L bs tx Bs Ts)) spec Member)as(h & outer & Ptr & Val & Rs).
change(gas_cell en tx 32=Word(table_address outer))in Val.
assert(A:tab=table_address outer)by congruence;subst tab.
unfold heap_ptr_at in Ptr;rewrite Hen in Ptr;injection Ptr as <-.
assert(Target:exists h q,heap_ptr_at en h /\table_address q=table_address outer /\truncate_row en h q)
by(exists next,outer;auto).
assert(Pres:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(combine_runtime_regions s bs tx msg fence first extra base Rt R)as Both.
apply(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I)).
refine(reserved_tables_across_journal s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After (or_intror Own) _ _ De Be (fun a Bound0=>Jf a(or_introl Bound0))).
all:assumption. }
pose proof(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
pose proof(runtime_delete_writes en fin outer next rv (proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall X,runtime_tables_owning s bs tx msg fence first X ->
forall b len a,X b len ->w2n tx<=w2n b ->contained_word b len a ->memory t a=memory s a).
{ intros X Rx b len a O Low C.
destruct(Pres X Rx)as(h2 & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
destruct(row_binding_member en tx _ _ spec Tx Member)as(pre & item & post & Fresh & ((_ & Sl) & _)).
change (gas_cell en tx 32=Word(table_address item)) in Sl;rewrite Se in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd & Clear).
assert(item=outer)by(apply(reusable_address_unique en h2 next item outer Rd (proj1 Rs));congruence).
subst item;change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(Clear b len c k O Hit);unfold contained_word,segment_apart in *;lia.
- destruct Rx as(h3 & _ & _ & _ & P3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in P3;rewrite H in P3;injection P3 as <-.
destruct(Bounds b len O)as(_ & _ & End);apply Jf;unfold contained_word in C;lia. }
assert(P:heap_ptr_at t next).
{ change(heap_ptr_at(state_frame t)next);rewrite Ft;change(heap_ptr_at fin next).
unfold heap_ptr_at;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
split.
2:{ unfold gas_cell;apply(Keep base R tx 72);[left;right;auto|lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h0);lia);lia. }
split.
- apply(caller_table_links_frame fin t Ft).
exact(payment_runtime_delete en fin bs tx msg fence first base spec _ rv Pen
ltac:(left;left;left;auto) ltac:(left;right;auto) L Member Se Me Te Ev).
- split;[|split;[|split]].
+ apply setter_full;split.
* intros a Hi;change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c & len & Seg & C0);pose proof(row_segments_below en next outer c len Rs Seg);unfold contained_word in C0;lia.
* split.
-- intros k I;

exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_jdel)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run).

-- split;[exact Dom|].
intros low(h & Ph & Rg);unfold heap_ptr_at in H;rewrite H in Ph;injection Ph as <-.
exists next;split;[exact P|lia].
+ exact(preserve_reservations_trans s fin t bs tx msg fence first (preserve_reservations_trans s en fin bs tx msg fence first Pres Del)
(preserve_reservations_frame fin t bs tx msg fence first Ft)).
+ intros X Rx b len O Low a C;exact(Keep X Rx b len a O ltac:(lia) C).
+ refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
exact(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen (Del base Pen)
Member ltac:(intros sp [->| ->];cbn;lia) Se Me Te (or_intror Ev)).
Qed.
End Qz2fd5.

Module Qz2fd6.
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
Import Qzd65 Qz227c Qz182f Qz252d Qzd4 Qz3 Qz16a Qz4a Qz1321 Qz18 Qzdf7 Qz2347 Qz2fd4 Qze97 Qz5 Qz670 Qz8f2 Qz159 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma clear_make_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->storage_key_order bs tx ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros M R Links (Lo & Hi) Key Run.
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(storage_key_range s t (block_key_address bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(T:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r & b & len & I & S & C)]]];apply W;unfold contained_word in C;try lia.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold segment_apart in Away;lia. }
split.
2:{ unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia. }
split.
- refine(payment_links_window s t bs tx msg fence first hp hp _ (block_key_address bs) 64 0 R H T (N.le_refl _)
(or_intror(conj Lo Hi)) ltac:(left;left;left;right;right;right;left;left;left;split;reflexivity)
ltac:(now rewrite Gl) ltac:(now rewrite Gl) D B (N.le_0_l _) (or_introl eq_refl) _ Links).
intros a _ _ Off;apply W;lia.
- split;[|split;[|split]].
+ apply setter_full;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
+ exact(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
T Al (conj(N.le_refl _)Lim) ltac:(now rewrite Gl) ltac:(now rewrite Gl) D B Keep).
+ intros owns Rt b len O Lb a C;apply W;unfold contained_word in C;lia.
+ exact(key_buffer_records s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
Qed.
End Qz2fd6.

Module Qz2fd7.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz2480 Qz252d Qzd4 Qz3 Qz1b0b Qz1 Qz4a Qz18 Qzed2 Qz2482 Qz2fd4 Qz1659 Qzeff Qze97 Qz1844 Qzf0d Qz5 Qz670 Qzc08 Qz25d1 Qzf79 Qz8f2 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma clear_mark_effect {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab ret:
let key:=block_key_address bs in
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->w2n key+59<=w2n tx ->
gas_cell s tx 24=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros key M R Links Gap Slot T K V Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & Top & Fit & Bs & Ts & _ & Tx & _ & Group & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
destruct(Rows spec Member)as(h & r & Ptr & Val & Tr).
change(gas_cell s tx 24=Word(table_address r))in Val.
assert(A:table_address r=tab)by congruence.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(bound_row_nth _ _ _ 2%nat spec Tx eq_refl)as(q & AtQ & (_ & Eq) & Width & _).
change(gas_cell s tx 24=Word(table_address q))in Eq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Id:r=q)by(eapply(reusable_address_unique s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;change(table_bytes r=52)in Width.
assert(Q:query_tx_key s tab key).
{ exists hp,r;refine(conj H(conj A(conj Tr(or_intror _)))).
apply(older_row_query s hp r key Tr).
pose proof(Fields spec tab Member Slot);rewrite A,Width;lia. }
assert(L:caller_table_links t).
{ exact(payment_runtime_set_by s t bs tx msg fence first base false spec tab key (n2w 1) ret R
ltac:(left;left;left;auto) ltac:(left;right;auto) Links ltac:(discriminate 1) Member Slot M T K V (or_introl Q) Run). }
assert(Post:forall extra,runtime_tables_owning s bs tx msg fence first extra ->
runtime_tables_owning t bs tx msg fence first extra /\
(forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a)).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
destruct(query_tx_tables s t bs tx msg fence first spec tab key (n2w 1) ret both
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
M (combine_runtime_regions s bs tx msg fence first extra base Rt R) Member Q Slot T K V Run)as(Fin & Keep & _).
split;[exact(runtime_table_restriction t bs tx msg fence first both extra (fun b len I=>or_introl I) Fin)|].
intros b len a O;exact(Keep b len a (or_introl O)). }
pose proof(w2n_lt hp)as Dim.
split.
2:{ unfold gas_cell;apply(proj2(Post base R) tx 72);[left;right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
refine(conj L(conj _(conj (fun X G=>proj1(Post X G))(conj _ _)))).
- destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(Keys & top & P & _ & Grow).
apply setter_full;split.
+ rewrite <-A in T;exact(reusable_set_high s t hp r key(n2w 1)ret (proj1 Tr) H Lim M T K V Run).
+ split;[intros k I;apply Keys;cbn[setter_layout_keys map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h & Ph & Rg);unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
exists top;split;[exact P|lia].
- intros X G b len O _ a;exact(proj2(Post X G)b len a O).
- split.
+ unfold gas_cell;apply(proj2(Post base R) fence (w2n first-w2n fence));[right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros _;destruct(proj1(Post base R))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & D & _).
split;apply(proj1(proj2(L bs tx B D)));cbn;auto 10.
Qed.
End Qz2fd7.

Module Qz2fd8.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import Qzd65 Qz25d4 Qz10d5 Qz3 Qz16e2 Qz16e8 Qz1e6f Qzd52 Qz18 Qz81 Qz2fd4 Qz2fd5 Qz2fd6 Qz2fd7 Qz2fd2 Qz2e17 Qze97 Qz5 Qz1e Qz8f2 Qz1e69 Qz22e7.
Open Scope N_scope.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Opaque evaluate guest_table guestAst.

Definition publication_clears {F}(start:state 64 F):Prop:=
forall en t bs pl rows n bo arr tx log builder msg fence first ret,
reached Qz1e.entry_call start clear_storage en ->mapped en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->creation_journal_names en log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
publication_effect bs tx msg fence first en t.

Theorem clears_from_start input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
publication_clears (set_clock k s0).
Proof.
intros D en t bs pl rows n bo arr tx log builder msg fence first ret Root M R Links (J & Cap) Before After Run.
pose proof R as(h & _ & _ & _ & _ & _ & Lim & BL & TL & MF & Ff & Fh & Bs & Ts & _).
set(key:=block_key_address bs).
destruct(clear_storage_key input ctxt s0 k en clear_storage en bs tx log D Root (reached_root _ _) Bs Ts J BL)as(Buf & Gap).
fold key in Gap.
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
refine(proj1(publication_clear bs tx msg fence first en t ret M Links Run _)).
intros b u v value Kind At Mu ((Lu & _ & Pu & _) & Cell) Eval _.
pose proof(Pu (message_table_regions bs pl rows n bo arr tx log builder fence first) R)as Ru.
pose proof Ru as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tu & _).
pose proof(proj1 M)as Code.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
destruct Kind as[->|[->| ->]].
- destruct(clear_storage_set_operands en u tx Code At Tu)as(tab & arg & _ & Field & T & K & V).
pose proof(reached_mark_key en u key Code Buf ltac:(pose proof(w2n_lt tx);lia) At)as Key.
exact(clear_mark_effect u v bs pl rows n bo arr tx log builder msg fence first tab value Mu Ru Lu ltac:(fold key;lia) Field T Key V Eval).
- refine(clear_make_key u v bs pl rows n bo arr tx log builder msg fence first value Mu Ru Lu (conj Low (N.le_trans _ _ (w2n tx) Gap ltac:(lia))) _ Eval).
rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto].
- destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
refine(clear_delete_effect u v bs pl rows n bo arr tx log builder msg fence first tab arg value Mu Ru Lu _ Before After (eq_trans Cell Slot) Tab Arg Eval).
split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
Qed.
End Qz2fd8.

Module Qz2fd9.
Import Base Classical.
Import words.
Import panSem.
Import Qze97 Qzd60 Qzed2 Qz127e Qz1282 Qz12bc Qz129a Qz22e7 Qz129d Qz129f Qz8c5 Qz6a5 Qz159 Qz8f2 Qzd4 Qz184 Qzc0c Qzebc Qzc08.
Open Scope N_scope.
Import ListNotations.

(* Recover the two lookup rows from the receipt driver's existing
   registration, matching the runtime witnesses by address. *)
Lemma receipt_lookup_indexes {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->w2n(block_key_address bs)+59<=w2n tx ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R Links Gap;split;[exact R|].
destruct R as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Bind & _ & Group & _).
destruct(Links bs tx B T)as(Order & Fields & Block).
assert(Row:forall spec,List.In spec tx_rows ->
exists item,leaf_table_slot s tx(record_offset spec)(table_address item) /\
truncate_row s hp item /\table_bytes item=record_key_size spec).
{ intros spec I.
destruct(row_binding_member s tx tx_rows fresh spec Bind I)as(pre & actual & post & Ord & Slot & Width & _).
assert(J:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual J))as Ready.
destruct(Fields spec I)as(top & r & H & V & Tr).
assert(E:actual=r)by(apply(reusable_address_unique s hp top actual r Ready (proj1 Tr));
pose proof(proj2 Slot)as WordAt;rewrite V in WordAt;now injection WordAt).
subst r;exists actual;refine(conj Slot(conj(conj Ready (proj2 Tr))Width)). }
split.
- assert(I:List.In (Build_record_table 40 52 56 8) tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Row _ I)as(item & Slot & Tr & Width).
exists hp,item;refine(conj Ptr(conj Slot(conj Tr(conj Width _)))).
pose proof(Order _ _ I(proj2 Slot));lia.
- split;[|exact Block].
destruct(Row (Build_record_table 8 20 24 32) (or_introl eq_refl))as(item & Slot & Tr & Width).
exists hp,item;exact(conj Ptr(conj Slot(conj Tr Width))).
Qed.
End Qz2fd9.

Module Qz2fda.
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
Import Qz2ef Qz24cd Qz229a Qz2209 Qz220e Qz23fc Qz252d Qz3 Qz1 Qz44f Qz1c5a Qz23 Qz12bc Qz18 Qze7 Qz2ac Qz5d5 Qze3e Qz81 Qz8b8 Qz2fd9 Qzbfc Qz203d Qze3 Qze97 Qz5 Qzab5 Qz1e Qz8f2 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma publication_created_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=function_body guestFn_get_account in
reached Qz1e.entry_call start opt en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+59<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t /\setter_protected en t /\relocation_step en t bs tx msg fence first /\record_frame en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(receipt_lookup_indexes en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
destruct(creation_account_frames input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P (conj R(conj(proj2(proj2 Ix))(conj Fields Rows))) Key New Floor Run Time)
as(((h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _) & (_ & BI) & Ft & Rt) & Pass & Rec).
split.
{ intros b u E G;rewrite B in E;rewrite T in G;injection E as <-;injection G as <-;auto. }
split;[|exact(conj Pass Rec)].
destruct(created_key_reads en bs tx msg fence first target New (proj2(proj2 Ix)))as(TK & _).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(reached_optional_return_high input ctxt s0 k en t rv D Root Run)as(args & ls0 & result & z & A0 & L0 & Get0 & HighK).
pose proof Run as Whole.
pose proof(reached_root opt en)as Site.
unfold opt in Site,Run;rewrite get_account_shape in Site,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qze7.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).
pose proof(table_resident_key_frame en e tx 8 20 target eq_refl TK)as Tk.
pose proof(reached_trans _ _ _ _ _ _ Root Read)as AtOpt.
pose proof(reached_return_time _ _ _ _ Read)as Bound.
rewrite Run in Bound;change(clock t<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(lookup_indexes_data en e bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)).
intros p P0;split.
- intros a A B0;rewrite HighK by exact A.
exact(resident_high input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt Re Tk K P0 B0 A U P Get0 Low).
- split.
+ intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
* rewrite P0;exact(get_account_returns_scratch en t p rv Me P0 Whole).
* apply(get_account_frame_keys en t _ (proj1 Me)Whole);cbn in I;intuition congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(get_account_heap_grows en t low rv (proj1 Me) A Whole).
Qed.
End Qz2fda.

Module Qz2fdb.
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
Import Qz1c5b Qz21de Qz229a Qz24de Qz2244 Qz22eb Qz220e Qz252d Qz3 Qz1 Qz44f Qz23 Qz12a0 Qz1ebf Qz12bc Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz55 Qz2f53 Qz2fd9 Qz2fda Qze3 Qze97 Qz5 Qz12ab Qz1e Qz8f2 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma publication_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=function_body guestFn_get_account in
reached Qz1e.entry_call start opt en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+59<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->has_word en(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t /\setter_protected en t /\relocation_step en t bs tx msg fence first /\call_records en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(receipt_lookup_indexes en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
assert(Q:receipt_query en bs tx target).
{ destruct New as[S|N];[now left|right;exact(created_key_reads en bs tx msg fence first target N (proj2(proj2 Ix)))]. }
pose proof(proj2(receipt_getter_record input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Run Time Floor target Q Key Ix))as Records.
destruct New as[Sep|Made].
2:{ destruct(publication_created_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key Made Run Time)as(L & H & Pass & _).
exact(conj L(conj H(conj Pass Records))). }
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target Ix Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target (proj2(proj2 Ix)) Mode)as(Tx & Bl).
split.
2:{ exact(conj(getter_protected input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first target
D Root (path_mapped _ _ _ _ Map Root) R Tx Key U P Run Time)
(conj(readable_getter_relocation input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P Ix Key (or_introl Sep) Floor Run Time) Records)). }
assert(Post:indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first).
{ refine(returning_account_frame_k input ctxt s0 k opt en en t rv
(fun u=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first) D Root
(reached_root _ _)(conj R(conj(proj2(proj2 Ix))(conj Fields Rows))) _ _ _ _ Run).
- intros u w Frame L.
exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Indexes & Ord & L) Heap.
exact(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord L Heap).
- intros u w v At Fr Ad L Body.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(returning_initialized_indexed_optional input ctxt s0 k u w v lower bs pl rows n bo arr tx log builder msg fence first target
D (reached_trans _ _ _ _ _ _ Root At) U P ltac:(lia) L Floor (Ad target Key) Sep Body). }
destruct Post as((h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _) & (_ & BI) & Ft & Rt).
intros b u E G;rewrite B in E;rewrite T in G;injection E as <-;injection G as <-;auto.
Qed.
End Qz2fdb.

Module Qz2fdc.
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
Import Qz229a Qz3 Qz1 Qz44f Qz1ebf Qz5d5 Qz81 Qz2fdb Qz2fd2 Qze97 Qz5 Qz1e Qz8f2 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition publication_getters {F}(start:state 64 F) lower:=
forall en t target rv bs pl rows n bo arr tx log builder msg fence first,
reached Qz1e.entry_call start (function_body guestFn_get_account) en ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+59<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->has_word en(strlit "addr")target ->
(separated_block_account_key bs target \/created_key en bs tx msg fence first target) ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
publication_effect bs tx msg fence first en t.

Lemma getters_from_start input ctxt s0 k lower bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=bound ->publication_getters start bound.
Proof.
intros D start U P Le en t target rv bs pl rows n bo arr tx log builder msg fence first Root Floor Gap R Links Key New Run Time.
destruct(Qz2fdb.publication_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key New Run (N.le_trans _ _ _ Le Time))as(L & H & Pass & C).
refine(conj L(conj H(conj _(conj _ C)))).
- intros X G;exact(proj1(Pass X G)).
- intros X G;exact(proj2(Pass X G)).
Qed.
End Qz2fdc.

Module Qz2fdd.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz22e9 Qz662 Qz21de Qz25b9 Qz25be Qz1c0c Qz21df Qz182f Qz252e Qz22d7 Qz1839 Qzd4 Qz3 Qz1b0b Qz1 Qz1e6f Qz4a Qzd52 Qz18 Qz2ac Qz81 Qz2347 Qz2482 Qz22fe Qz2e1a Qz1659 Qz1c2f Qzdd3 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Import Qz25d2 Qz229a Qz2480 Qz1ebf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition journal_row (codeWrite:bool):=if codeWrite then code_row_spec else Build_record_table 16 20 24 32.
Definition journal_input {F}(s:state 64 F)bs tx msg fence first key (codeWrite:bool):Prop:=
if codeWrite then
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns key 32) /\
(forall a,query_words key 32 a ->contained_word key 32 a)
else separated_block_account_key bs key \/created_key s bs tx msg fence first key.

Lemma publication_journal {F}(s t:state 64 F) codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->journal_input s bs tx msg fence first key codeWrite ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->
gas_cell s tx (record_offset (journal_row codeWrite))=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
caller_table_links t /\preserves_reservations s t bs tx msg fence first /\call_records s t tx msg /\
setter_words s t bs tx msg fence first /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M R Links Input Before After (J & Cap) Slot T K V Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(returning_jset_writer_frame (function_body guestFn_jset) s s t hp log tab key value ret M H Lim Fit J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(Pre:forall X,runtime_tables_owning s bs tx msg fence first X ->X log journal_bytes ->
runtime_tables_owning en bs tx msg fence first X).
{ intros X Xs O;refine(reserved_tables_across_journal s en bs tx msg fence first hp next X log Xs H Hen Aln Span Before After O BG TG De Be _).
intros a End;apply Jf;left;exact End. }
pose proof(Pre base R Own)as Pen.
pose proof Pen as(h0 & os & fs & ws & Ptr & _ & _ & Bl & Tx & Fm & Mf & Fh & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first hp next base log journal_bytes 0 R H Hen
(proj1 Span) (or_intror(conj Before After)) (or_introl Own) BG TG De Be (N.le_0_l _) (or_introl eq_refl) _ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
assert(Member:List.In (journal_row codeWrite) tx_rows)by(destruct codeWrite;cbn;auto 10).
assert(Se:gas_cell en tx (record_offset (journal_row codeWrite))=Word tab).
{ pose proof R as(h1 & _ & _ & _ & H1 & _ & _ & _ & T1 & F1 & F2 & F3 & _).
unfold heap_ptr_at in H1;rewrite H in H1;injection H1 as <-.
rewrite <-Slot;unfold gas_cell;apply Jf;[left|];destruct codeWrite;cbn[record_offset journal_row code_row_spec];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(proj1(proj2(L bs tx Bs Ts)) (journal_row codeWrite) Member)as(hr & r & Pr & Sr & Tr).
change(gas_cell en tx (record_offset (journal_row codeWrite))=Word(table_address r))in Sr.
assert(A:table_address r=tab)by congruence.
unfold heap_ptr_at in Pr;rewrite Hen in Pr;injection Pr as <-.
assert(Entries:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Pre both (combine_runtime_regions s bs tx msg fence first extra base Rt R) (or_intror Own))as P.
exact(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I) P). }
assert(Undo:query_tx_key en tab key).
{ destruct codeWrite.
- destruct Input as((X & Rx & O) & Q).
exact(payment_resident_query en tab key(resident_from_undo en tab key
(hash_undo_key en bs tx msg fence first X tab next r key (Entries X Rx) O Q Se Hen A Tr))).
- exists next,r;refine(conj Hen(conj A(conj Tr _))).
refine(account_query en bs tx msg fence first base tab next r key Pen (proj1(L bs tx Bs Ts)) _ Se Hen A Tr).
destruct Input as[Early|Held];[now left|right;exact(created_key_keep s en bs tx msg fence first key Entries Held)]. }
split.
{ apply(caller_table_links_frame fin t Ft).
refine(payment_runtime_set_by en fin bs tx msg fence first base false (journal_row codeWrite) tab key value rv Pen
ltac:(left;left;left;auto) ltac:(left;right;auto) L ltac:(discriminate 1) Member Se Me Te Ke Ve (or_introl Undo) Ev). }
assert(Post:forall extra,runtime_tables_owning s bs tx msg fence first extra ->runtime_tables_owning fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(combine_runtime_regions s bs tx msg fence first extra base Rt R))as P.
destruct(query_tx_tables en fin bs tx msg fence first (journal_row codeWrite) tab key value rv both
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
Me P Member Undo Se Te Ke Ve Ev)as(Fin & _).
exact(runtime_table_restriction fin bs tx msg fence first both extra (fun b len I=>or_introl I) Fin). }
split.
- intros extra Rt;exact(beacon_runtime_frame_only fin t bs tx msg fence first extra Ft(Post extra Rt)).
- split.
+ pose proof Pen as Re.
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first
(journal_row codeWrite) tab rv Re (Post base R)
Member ltac:(intros spec [->| ->];destruct codeWrite;cbn;lia) Se Me Te _).
left;exists key,value;auto.
+ split.
* intros X G b len O Low a C.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first (journal_row codeWrite) tab key ret value a
M R Before After J Cap Member Slot T K V (reached_root _ _) Run (ex_intro _ X(ex_intro _ b(ex_intro _ len(conj G(conj O(conj (or_introl Low) C))))))).
* exact(tx_jset_high _ s s t bs pl rows n bo arr tx log builder msg fence first (journal_row codeWrite) tab key ret value
M R Before After J Cap Member Slot T K V (reached_root _ _) Run).
Qed.
End Qz2fdd.

Module Qz2fde.
Import Qz6a5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz662 Qz25b9 Qz252d Qzd4 Qz3 Qz1 Qz1e6f Qzd52 Qz18 Qz2ac Qz81 Qz2fdd Qz2fd2 Qz1659 Qzdd3 Qze97 Qz5 Qz670 Qzf79 Qz159 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma publication_row_effect {F}(s t:state 64 F) codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->journal_input s bs tx msg fence first key codeWrite ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->
gas_cell s tx (record_offset (journal_row codeWrite))=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
publication_effect bs tx msg fence first s t.
Proof.
intros M R Links Input Before After Names Slot T K V Run.
destruct(publication_journal s t codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret
M R Links Input Before After Names Slot T K V Run)as(Lt & Pass & Records & W & High).
refine(conj Lt(conj (setter_full s t _)(conj Pass(conj W Records)))).
destruct Names as(Journal & Cap).
destruct R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & Bs & Ts & _ & _ & _ & Gr & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(returning_jset_writer_frame (function_body guestFn_jset) s s t hp log tab key value ret M H Lim Fit Journal Cap T K V (reached_root _ _) Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byt & _).
destruct(setter_layout_globals en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys & top & P & _ & Grow).
split;[exact High|].

split.
+ intros k I;rewrite(f_equal globals Ft:globals t=globals fin);rewrite Keys by(cbn[setter_layout_keys map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h & Ph & Rg);unfold heap_ptr_at in H;rewrite H in Ph;injection Ph as <-.
exists top;split;[unfold heap_ptr_at;rewrite(f_equal globals Ft:globals t=globals fin);exact P|lia].
Qed.

Lemma publication_code_effect {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->runtime_message_tables origin bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->hash_reservations origin s bs tx msg fence first key ->
(forall a,query_words key 32 a ->contained_word key 32 a) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
publication_effect bs tx msg fence first s t.
Proof.
intros M Orig Links Hash Q Before After Names Slot T K V Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(both:=fun b len=>base b len \/(b=key /\len=32)).
pose proof(Hash base Orig)as Both.
refine(publication_row_effect s t true bs pl rows n bo arr tx log builder msg fence first tab key value ret M
(runtime_table_restriction s bs tx msg fence first both base (fun b len I=>or_introl I) Both) Links _ Before After Names Slot T K V Run).
split;[exists both;split;[exact Both|right;split;reflexivity]|exact Q].
Qed.
End Qz2fde.

Module Qz2fdf.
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
Import Qz1372 Qz21bc Qz2341 Qz2344 Qz184b Qz29bc Qzd4 Qz4a Qzde Qz1376 Qz1374 Qz136f Qz2fc5 Qz2fc4 Qz3ab Qz1981 Qz1377 Qz5 Qz1375 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition deposit_high {F}(en mid:state 64 F) (child:word 64):=
(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) /\
(forall k,List.In k [strlit "scratch_ptr";strlit "frame_mem_ptr"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k).

Lemma deposit_high_from_record {F}(en mid:state 64 F)child (rec:word 64):
frame_record child ->w2n rec<=w2n child ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory en a) ->
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k) ->
deposit_high en mid child.
Proof.
intros Fc Low H K;split;[intros a Above;apply H;[lia|apply recovery_away;auto]|].
intros k I;apply K;cbn in I|-*;tauto.
Qed.

Lemma deposit_packet_frame (en mid:T) child parent prev rest bs tx msg fence first:
(forall p r,List.In(p,r)((parent,prev)::rest) ->
frame_record p /\w2n child+280<=w2n r /\full_packet en p r) ->
deposit_high en mid child ->
memaddrs mid=memaddrs en ->
(forall low,allocated_through low(globals en) ->allocated_through low(globals mid)) ->
preserves_regions en mid bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->parked_words en mid p) ->
pop_transfer en mid parent prev rest bs tx msg fence first /\
forall p r,List.In(p,r)rest ->forall b len,relocated_segment mid p b len ->relocated_segment en p b len.
Proof.
intros Pack (High & _) D Grow Pass Park.
destruct(Pack parent prev (or_introl eq_refl))as(Fr & Low & Full).
assert(Span:pop_span en en mid parent rest).
{ refine(conj D(conj Grow(conj _ (fun p r I b len=>Park p r (or_intror I) b len)))).
pose proof Full as(tab & k & n & o & cap & z & w & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros q Q;pose proof(full_pair en parent prev Full)as Pair.
destruct(pair_cells_above en parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(packet_heap_reserved en parent prev hp q Pair Fr H Q Below)as(b & len & Part & Cell).
exact(Park parent prev (or_introl eq_refl) b len Part q Cell).
- apply High;lia. }
assert(Both:forall p r,List.In(p,r)rest ->forall b len,relocated_segment en p b len <->relocated_segment mid p b len).
{ intros p r I b len.
destruct(Pack p r (or_intror I))as((_ & Roof & _) & Base &
(tab & k & n & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _ & Order & _)).
change scratchEnd with 2965299200 in Roof.
assert(Slot:gas_cell mid p 136=gas_cell en p 136).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Hdr:forall i,List.In i [32;40;48;80] ->gas_cell mid tab i=gas_cell en tab i).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt p);lia);lia. }
split;[exact(relocated_back_five mid en p tab b len (eq_trans Slot Pub) (eq_sym Slot) (fun i J=>eq_sym(Hdr i J)))|
exact(relocated_back_five en mid p tab b len Pub Slot Hdr)]. }
split;[exact(conj Full(conj Span(conj Pass(fun p r I b len=>proj1(Both p r I b len)))))|
exact(fun p r I b len=>proj2(Both p r I b len))].
Qed.

Lemma deposit_entry_packets (x en:T) root stack child rec parent prev rest bs tx msg fence first:
nested_frames root stack ((child,rec)::(parent,prev)::rest) ->
tail_full x ((parent,prev)::rest) ->
epilogue_protected x en ->
pop_transfer x en parent prev rest bs tx msg fence first ->
forall p r,List.In(p,r)((parent,prev)::rest) ->
frame_record p /\w2n child+280<=w2n r /\full_packet en p r.
Proof.
intros N Pack (High & _) (Full & (D & Grow & W & Park) & _) p r I.
destruct(nested_records_above _ _ _ _ _ N p r I)as(L & Fp).
split;[exact Fp|split;[exact L|]].
destruct I as[E|I].
- injection E as <- <-;exact(full_packet_frame x en parent prev Full D Grow W).
- inversion N as[|root0 stack0 parent0 prev0 tail child0 rec0 NP Fr Below Gap];subst.
pose proof Full as(tab & k & n & o & cap & z & w & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
refine(tail_full_reserved x en root stack0 parent prev rest hp NP
(fun a b J=>Pack a b(or_intror J)) H D Grow _
(fun a b c len J=>Park a b J c len) p r I).
intros a A;apply High;change(w2n heap_limit)with scratchStart.
destruct(nested_frame_geometry _ _ _ NP)as(((P & _) & _) & _);lia.
Qed.
End Qz2fdf.

Module Qz2fe0.
Import Qz159.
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
Import Qz2fd0 Qz21bc Qz2544 Qz2345 Qz2344 Qz182f Qz25ba Qz29bc Qzd4 Qz3 Qz1 Qz325 Qz4a Qzde Qz1864 Qz8b1 Qz18 Qz81 Qz55 Qz2348 Qz2fdf Qz1981 Qz1377 Qz1828 Qz5 Qz670 Qzddd Qz22e7 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition publication_frame {F}(en mid:state 64 F) child message bs tx msg fence first (frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qz325.finish_body en (function_body guestFn_set_code)x ->
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) ->mapped x ->active_child x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
gas_cell x child 160=panSem.Word(n2w 0) ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->has_word x(strlit "addr")key ->
gas_cell x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
preserves_reservations en x bs tx msg fence first ->caller_table_links x ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
memory_globals mid=memory_globals y ->memaddrs mid=memaddrs y ->be mid=be y ->
gas_cell y msg 32=gas_cell x msg 32 /\deposit_high x y child /\preserves_regions x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory y a=memory x a) /\
gas_cell y child 160=panSem.Word(n2w 0) /\caller_table_links y.

Lemma published_regions (en mid:T) child message bs tx msg fence first frames:
mapped en ->active_child en child ->frame_record child ->
reserved_chain en bs tx msg fence first frames ->caller_table_links en ->
returned_deposit en en mid child message ->
publication_frame en mid child message bs tx msg fence first frames ->
gas_cell mid msg 32=gas_cell en msg 32 /\deposit_high en mid child /\preserves_regions en mid bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->parked_words en mid p) /\
gas_cell mid child 160=panSem.Word(n2w 0) /\caller_table_links mid.
Proof.
intros M A Fr (owns & R & Seg) Links Ret Publish.
pose proof R as(hp & os & fs & ws & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(returned_setter en en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }

assert(Pass:preserves_reservations en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(reserved_tables_across_fresh_region en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I) Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
destruct(Publish x y rv hp len key At Step Mx Ax (proj2 Safe (strlit "scratch_ptr") ltac:(cbn;tauto)) Zero Code Len Addr Cell Msg Small Bound Pass
(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links) Body MG D B)
as(Target & (Wy & Ky) & Reg & Park & Flag & L).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
{ unfold gas_cell in Target|-*;rewrite Mem,Target;apply(table_older_words _ _ _ _ Step).
pose proof R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Room & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- split.
+ intros q Above;rewrite Mem,(Wy q Above);apply(proj1 Safe);[pose proof(proj1 Fr);lia|apply recovery_away;auto].
+ intros k I;rewrite Glb,(Ky k I);apply(proj2 Safe);cbn in I|-*;tauto.
- split.
+ intros Q Tq;destruct(Reg Q (Pass Q Tq))as(Q1 & R1 & Sub).
exists Q1;split;[|exact Sub].
exact(runtime_tables_heap_frame y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb) ltac:(intros;now rewrite Mem)).
+ split.
* intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _ (proj1(Seg p r I b len0 Part)))as(_ & _ & End).
destruct Cell0;lia.
* split;[unfold gas_cell;now rewrite Mem|exact(caller_table_links_data y mid MG D B L)].
Qed.
End Qz2fe0.

Module Qz2fe1.
Import Qz2fd8.
Import Qz2fd3 Qz182f.
Import Qz2fdc Qz229a Qz1ebf Qz8f2.
Import Qz2fde Qz1e6f Qz2ac.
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
Import Qzd65 Qz662 Qzd4 Qz3 Qz1 Qz325 Qz44f Qz4a Qzde Qz8b1 Qz18 Qz81 Qz8b8 Qz1e8e Qz2fe0 Qz2fd2 Qz1981 Qze3 Qze97 Qz5 Qz670 Qz1e Qzddd Qz22e7 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation root:=(function_body guestFn_set_code).

Lemma writers_publish {F}(start en mid z:state 64 F) result child message bs pl rows n bo arr tx log builder msg fence first frames:
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
reached Qz1e.entry_call start Qz325.finish_body en ->
evaluate(Qz325.finish_body,en)=(result,z) ->
publication_getters start (clock z) ->publication_clears start ->w2n(block_key_address bs)+59<=w2n tx ->
creation_journal_names en log ->(exists floor,creation_journal_bounds bs tx log bo arr floor) ->
frame_record child ->(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain en bs tx msg fence first frames ->
(exists key,gas_cell en message 32=panSem.Word key /\
w2n child+280<=w2n(message+n2w 32)%w /\created_key en bs tx msg fence first key) ->
publication_frame en mid child message bs tx msg fence first frames.
Proof.
intros M Base Low Reach End Get Clear Gap Names (floor & Before & Bo & Arr & Tx & _) Fr (sp & Sp & Bound) R (owns & Rt & Seg) (addr & Target & Above & Held)
x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run _ _ _.
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof(Pass (message_table_regions bs pl rows n bo arr tx log builder fence first) R)as Rx.
assert(Ident:key=addr)by(rewrite (Msg Above),Target in Cell;congruence).
subst addr.
assert(Readable:separated_block_account_key bs key \/created_key x bs tx msg fence first key)
by(right;exact(created_key_keep en x bs tx msg fence first key Pass Held)).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
assert(E:publication_effect bs tx msg fence first x y).
{ refine(publication_updates bs tx msg fence first pl rows n bo arr log builder x y hp len key _ _ _ rv (clock z)
Mx Rx Links Code Len Addr (reached_set_code_workspace start x M Base (reached_trans _ _ _ _ _ _ Reach At))
Low Run Time _ _).
2:{ intros b u v w hash [->| ->] Hit Mu Prog Name Body TimeV.
- pose proof Prog as((Lu & _ & Pu & _) & _).
refine(Get u v key w bs pl rows n bo arr tx log builder msg fence first
(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ At Hit)) Low Gap
(Pu (message_table_regions bs pl rows n bo arr tx log builder fence first) Rx) Lu Name _ Body TimeV).
destruct Readable as[S|N];[now left|right;exact(created_key_keep x u bs tx msg fence first key Pu N)].
- pose proof Prog as((Lu & _ & Pu & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
refine(publication_commit bs tx msg fence first u v key w pl rows n bo arr log builder Mu (Pu base Rx) Lu Name Body _ _).
+ intros i j r tab value Site Mi (Li & _ & Pi & _) Slot T K V Ev.
refine(publication_row_effect i j false bs pl rows n bo arr tx log builder msg fence first tab key value r
Mi (Pi base(Pu base Rx)) Li _ Before ltac:(lia) _ Slot T K V Ev).
* destruct Readable as[S|N];[now left|right].
exact(created_key_keep u i bs tx msg fence first key Pi(created_key_keep x u bs tx msg fence first key Pu N)).
* exact(creation_journal_reached Qz325.finish_body en _ i log (proj1 Me) ltac:(split;reflexivity)
(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Hit Site)) Names).
+ intros i j r Site Mi Step Ev.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li & _ & Pi & _).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r
(reached_trans _ _ _ _ _ _ Reach Path) Mi (Pi base(Pu base Rx)) Li _ Before ltac:(lia) Ev).
exact(creation_journal_reached Qz325.finish_body en _ i log (proj1 Me) ltac:(split;reflexivity) Path Names). }
intros u v w tab desc hash Hit Mu ((Lu & _) & Hash) Q T K V Slot Body _.
refine(publication_code_effect x u v bs pl rows n bo arr tx log builder msg fence first tab hash desc w
Mu Rx Lu Hash Q Before ltac:(lia) _ Slot T K V Body).
exact(creation_journal_reached Qz325.finish_body en _ u log (proj1 Me) ltac:(split;reflexivity)
(reached_trans _ _ _ _ _ _ At Hit) Names). }
destruct E as(L & H & P & W & Records).
split;[exact(proj1 Records)|].
destruct(H sp (eq_trans Eq Sp))as(Mem & Keys & _).
destruct Fr as(Floor & Roof & _).
split.
- split;[intros q B;apply Mem;lia|intros k I;apply Keys;cbn in I|-*;tauto].
- split.
+ intros Q T;exists Q;split;[exact(P Q T)|auto].
+ split.
* intros p r I b size B q C;destruct(Seg p r I b size B)as(O & Lo).
exact(W owns (Pass owns Rt) b size O Lo q C).
* split;[|exact L].
rewrite <-Zero;unfold gas_cell;apply Mem;
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);
rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2fe1.

Module Qz2fe2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz467 Qz18 Qz54 Qz3ab Qz1646 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma deposit_prefix_growth {F}(en sn mid:state 64 F):
mapped en ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
memaddrs mid=memaddrs en /\
forall low,allocated_through low(globals en) ->allocated_through low(globals mid).
Proof.
intros M Eq Run.
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal memaddrs Eq))|].
intros low A.
rewrite <-(f_equal globals Eq:globals sn=globals en)in A.
refine(resuming_marked_heap_floor creation_finish_prefix sn mid low _ (proj1 Ms) _ _ _ A Run Logic.I);
vm_compute;reflexivity.
Qed.
End Qz2fe2.

Module Qz2fe3.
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
Import Qz2fcd Qz2fc5 Qz2fbf Qz1981 Qz1377 Qz5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma deposit_resources (en mid:T) parent prev rest bs tx msg fence first:
pop_transfer en mid parent prev rest bs tx msg fence first ->
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment mid p b len ->relocated_segment en p b len) ->
pop_resources en parent prev rest bs tx msg fence first ->
pop_roots en bs tx msg fence first ->
pop_resources mid parent prev rest bs tx msg fence first /\
pop_roots mid bs tx msg fence first.
Proof.
intros (Full & (_ & _ & Keep & _) & Pass & _) Back ((owns & R & Seg) & Log) (X & RX & Bs & Tx & Msg).
destruct(owned_pop_headers en mid parent prev Full Keep)as(H & Slot & Tab & Vec).
split.
2:{ destruct(Pass X RX)as(Y & RY & Sub).
exists Y;exact(conj RY(conj(Sub _ _ Bs)(conj(Sub _ _ Tx)(Sub _ _ Msg)))). }
split.
- destruct(Pass owns R)as(more & Ru & Sub).
exists more;split;[exact Ru|].
intros p r I b len Part.
assert(Old:relocated_segment en p b len).
{ destruct I as[E|I];[injection E as <- <-|exact(Back p r I b len Part)].
destruct Full as(tab & k & n & o & cap & z & w & Pub & _).
refine(relocated_back_five en mid parent tab b len Pub H _ Part).
intros i J;apply Tab;[now rewrite H|cbn in J;lia]. }
destruct(Seg p r I b len Old)as(O & Low);exact(conj(Sub _ _ O)Low).
- intros l data cap L D C Small Low.
rewrite(Vec l L 0 (or_introl eq_refl))in D.
rewrite(Vec l L 16 (or_intror eq_refl))in C.
rewrite Slot in L.
destruct(Log l data cap L D C Small Low)as(Above & Q & Rq & A).
destruct(Pass Q Rq)as(Y & RY & Sub).
split;[exact Above|exists Y;exact(conj RY(Sub _ _ A))].
Qed.
End Qz2fe3.

Module Qz2fe4.
Import Qz1adc.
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
Import Qz2c8 Qz31e Qz5 Qz3 Qz81 Qze1 Qz318 Qz1adb Qz61c Qz1010 Qz8b1.

Import Qz3e4 Qzf4d Qz325 Qz148.
Local Opaque evaluate guest_table.
Local Example finish_lexical_closure:
forallb(excluded_entry dispatch_finish_mark leaves_active)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false) leaves_active)(functions guestAst)=true /\
excludes_site(fun _=>false)leaves_active Qz325.finish_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma finish_dispatch_lexical {F}(en s:state 64 F):
code en=guest_table ->reached Qz325.finish_body en finish_dispatch s ->
lreach Qz325.finish_body en finish_dispatch s.
Proof.
intros C At;destruct finish_lexical_closure as(M & G & R).
exact(reached_mark_is_lexical _ _ _ _ _ _ M G R C At eq_refl).
Qed.
End Qz2fe4.

Module Qz2fe5.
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
Import Qz1b6e Qz184b Qz1f4d Qz1ea2 Qzd4 Qz1 Qz325 Qz148 Qz2b2 Qz4a Qzde Qz3d1 Qz8b1 Qz378 Qz18 Qz487 Qz494 Qze6f Qz48c Qz1b6b Qze93 Qz81 Qz54 Qz2fe4 Qz5 Qz1010 Qz3b9 Qz12c1 Qz1349 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition message_support {F}(en:state 64 F) child parent:=
rollback_ready en child /\
(forall ds a,lreach Qz325.finish_body en finish_dispatch ds ->memory ds=memory en ->
evaluate(incorporate_success_call,ds)=(None,a) ->
parent_fields ds a parent /\exists hp,heap_ptr_at a hp /\w2n hp<=scratchStart).

Definition parent_output_state {F}(en:state 64 F) parent:=
placed_stack en parent /\gas_cell en parent 216=panSem.Word(n2w 0) /\
exists hp,heap_ptr_at en hp /\w2n hp<=scratchStart.

Lemma parked_output_state {F}(start x en:state 64 F) child rec parent prev rest hp:
banked_buffer_head start x ->current_chain x child rec ((parent,prev)::rest) ->
holds(suspended_output parent rec)(memory x) ->frame_record parent ->w2n child<=w2n parent ->
heap_ptr_at x hp ->w2n hp<=scratchStart ->epilogue_protected x en ->
parent_output_state en parent.
Proof.
intros(c & r & fs & root & stack & Ex & Nested & Chain & _ & Park & _)
(A & B & Ch) (Zero & _) Fr Above Ptr Limit (High & Keys & _ & Grow).
pose proof(proj1 Ex)as(E & R & _ & Pl).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
apply Bool.andb_true_iff in Park as(Pk & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=232 ->gas_cell en parent i=gas_cell x parent i).
{ intros i I;apply High;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- refine(proj1(parked_stack_placement x en child parent prev rest Pl Above Pk _ _)).
+ intros i I;apply Copy;cbn in I;lia.
+ intros k I;apply Keys;cbn in I|-*;tauto.
- split;[rewrite Copy by lia;exact Zero|].
destruct(Grow (w2n hp) (ex_intro _ hp (conj Ptr (conj (N.le_refl _) Limit))))as(h & H & _ & L).
exists h;exact(conj H L).
Qed.

Lemma message_output_fields {F}(en s v:state 64 F) child parent prev p empty:
mapped en ->mapped s ->reached Qz325.finish_body en finish_dispatch s ->
frame_record child ->frame_record parent ->w2n child<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame s=state_frame(switch_parent en parent prev) ->
parent_output_state en parent ->message_support en child parent ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,s)=(None,v) ->
forall i,buffer_offset i ->gas_cell v parent i=gas_cell s parent i.
Proof.
intros M Ms At Fc Fr Above Low Gap Ev Cur Ch Empty Frame (Pl & Zero & hp & Ptr & Lim) (Ready & Merge) Which Run.
assert(Mem:memory s=memory en)by exact(f_equal (@memory _ _) Frame).
assert(Dom:memaddrs s=memaddrs en)by exact(f_equal (@memaddrs _ _) Frame).
assert(Byte:be s=be en)by exact(f_equal (@be _ _) Frame).
assert(K:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals s)k=FLOOKUP(globals en)k).
{ intros k E R;rewrite(f_equal (@globals _ _)Frame:globals s=globals(switch_parent en parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Stack:startup_stack s parent prev).
{ refine(conj Ev(conj Cur(conj(ex_intro _ empty Empty)_))).
destruct Pl as(b & h & cap & fp & top & P).
exists b,h,cap,fp,top;unfold gas_cell;rewrite Mem,!K by discriminate;exact P. }
assert(Room:return_room s parent prev)by(left;unfold gas_cell;rewrite Mem;exact Zero).
destruct Which as[->| ->].
- assert(Hp:heap_ptr_at s hp)by(unfold heap_ptr_at;rewrite K by discriminate;exact Ptr).
refine(failed_arm_buffer_room s v parent prev prev hp Ms Fr Stack Room Hp Lim Low Gap _ Run).
intros a Call;exact(rollback_ready_fields s a child parent Ms Ch Fc Fr Above (rollback_ready_frame en s child Mem Dom Byte Ready) Call).
- refine(returned_arm_buffer_room s v parent prev prev Ms Fr Stack Room Low Gap _ Run).
intros a Call;exact(Merge s a (finish_dispatch_lexical en s (proj1 M) At) Mem Call).
Qed.
End Qz2fe5.

Module Qz2fe6.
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
Import Qz2fdf Qz29c6 Qz29c7 Qzd4 Qzde Qz1376 Qz487 Qze6f Qz1b6b Qz54 Qz2fe3 Qz2fe5 Qz2fcd Qz2fc5 Qz2fcc Qz71b Qz1377 Qz5 Qz3b9.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition deposit_effect {F}(en mid:state 64 F) child parent prev rest bs tx msg fence first:=
deposit_high en mid child /\
pop_transfer en mid parent prev rest bs tx msg fence first /\
forall p r,List.In(p,r)rest ->forall b len,relocated_segment mid p b len ->relocated_segment en p b len.

Lemma switched_deposit_parent (en mid x:S) child parent prev rest bs tx msg fence first:
frame_record child ->frame_record parent ->w2n child+280<=w2n parent ->
deposit_effect en mid child parent prev rest bs tx msg fence first ->
state_frame x=state_frame(switch_parent mid parent prev) ->
parent_output_state en parent ->parent_push_fits en parent ->return_log en parent prev ->
pop_resources en parent prev rest bs tx msg fence first ->pop_roots en bs tx msg fence first ->
parent_push_fits x parent /\return_log x parent prev /\full_packet x parent prev /\
placed_stack x parent /\gas_cell x parent 216=panSem.Word(n2w 0) /\
pop_resources x parent prev rest bs tx msg fence first /\pop_owned x parent prev rest bs tx msg fence first.
Proof.
intros Fc Fr Gap ((High & Keys) & Transfer & Back) Eq ((b & sp & cap & fp & top & W) & Z & _) Fit Log Res Roots.
destruct(deposit_resources en mid parent prev rest bs tx msg fence first Transfer Back Res Roots)as(Rm & Root).
destruct(switched_resources mid x parent prev rest bs tx msg fence first Eq Rm)as(Rx & Own).
pose proof Transfer as(Full & (D & Grow & Cells & _) & _).
assert(Mem:memory x=memory mid)by exact(f_equal memory Eq).
assert(Keep:forall i,i<=232 ->gas_cell x parent i=gas_cell en parent i).
{ intros i I;unfold gas_cell;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
split;[unfold parent_push_fits,cell_nat;rewrite !Keep by lia;exact Fit|split].
- refine(log_slots en x parent prev _ Log);intros;apply Keep;lia.
- split.
+ refine(full_packet_frame en x parent prev Full (eq_trans(f_equal memaddrs Eq)D) _ _).
* intros l A;destruct(Grow l A)as(h & H & B).
exists h;rewrite(f_equal globals Eq:globals x=globals(switch_parent mid parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
* intros;rewrite Mem;now apply Cells.
+ refine(conj _(conj (eq_trans(Keep 216 ltac:(lia)) Z)(conj Rx (Own Root)))).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Eq:globals x=globals(switch_parent mid parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite (Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr")) by(cbn;tauto);exact W.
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
Import SourceAllocation.
Import extra.
Import alist.
Import Qzd65 Qz22e9 Qz182f Qz253d Qz487 Qz12fe Qz248f Qz54 Qz2fd9 Qze97 Qz5 Qz8f2 Qz6a5 Qz159 Qzebc Qz22e7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition pop_handles {F}(en:state 64 F) bs tx msg fence first:=
exists pl rows n bo arr log builder,lookup_handles en bs pl rows n bo arr tx log builder msg fence first.

Lemma switched_handles (en x:S) parent prev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->w2n(block_key_address bs)+59<=w2n tx ->
state_frame x=state_frame(switch_parent en parent prev) ->
pop_handles x bs tx msg fence first.
Proof.
intros R Links Gap Eq.
set(u:=switch_parent en parent prev).
assert(U:caller_table_links u).
{ intros b t B T;unfold u,switch_parent in B,T;cbn[set_global set_globals globals]in B,T;
rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order & Fields & Block).
assert(Keep:forall h,heap_ptr_at en h ->heap_ptr_at u h).
{ intros h H;unfold heap_ptr_at,u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h & r & H & Slot & Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(truncate_row_data en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h & r & H & Slot & Tr & W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(truncate_row_data en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
exact(preserve_reservations_frame u x bs tx msg fence first Eq O
(proj1(switch_keeps_reservations en parent prev bs tx msg fence first)O R)). }
exists pl,rows,n,bo,arr,log,builder;split.
- exact(receipt_lookup_indexes x _ _ _ _ _ _ _ _ _ _ _ _ Rx (caller_table_links_frame u x Eq U) Gap).
- split.
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End Qz2fe7.

Module Qz2fe8.
Import Qz4f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.
Import SourceSemantics.
Import Qz238c Qz182f Qz29c6 Qz29c7 Qzd4 Qzde Qz1376 Qz8b1 Qz18 Qz1b6b Qze93 Qz2fc8 Qz2fc9 Qz2fca Qz2fc4 Qz2fc7 Qz71b Qz1377 Qz5 Qz3b9 Qz238b Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

Lemma pop_create_result (x s t:S) ev rec rest r hp:
mapped s ->frame_record ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->
pop_older x s rest ->
(forall p q,List.In(p,q)rest ->forall b len,relocated_segment x p b len ->w2n b+len<=scratchStart) ->
evaluate(create_success_tail,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
pop_span x s t ev rest /\forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.
Proof.
intros M Fr St Ptr Hi Fit Log Full Old Bound Run Flow.
pose proof St as(Act & Cur & (empty & Emp) & Stack).
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(u & z & Mu & G & Du & Bu & Clear & Push & End).
assert(Slots:forall i,i=8 \/ i=16 \/ i=88 \/ i=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J;apply field_apart;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Su:startup_stack u ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by tauto;now rewrite G. }
assert(Fu:parent_push_fits u ev)by(unfold parent_push_fits,cell_nat in *;rewrite !Slots by tauto;exact Fit).
assert(Lu:return_log u ev rec)by(refine(log_slots s u ev rec _ Log);intros;apply Slots;tauto).
assert(Pre:pop_tail s u ev rec).
{ apply(pop_tail_keys s u ev rec Du Bu);[intros;now rewrite G|].
intros a A;apply Clear;intros i I;apply(pop_field_apart ev rec a i Fr A);cbn in I;lia. }
pose proof(pop_alloc_span x s u ev rec rest hp Fr Full Ptr Hi Old(fixed_pop_alloc s u ev rec Pre))as Span.
destruct(pop_push_suffix x s u z [Var Local(strlit "av")] ev rec rest r Mu Fr Su Fu Lu Full Bound Span Push Flow)
as(Heap & (D & Grow & W & Park) & Pass).
split.
{ intros a A;rewrite(f_equal memory End:memory t=memory z),Heap by lia.
apply(proj1(proj2(proj2 Pre)));left;lia. }
split.
- unfold pop_span;rewrite(f_equal memaddrs End:memaddrs t=memaddrs z),
(f_equal globals End:globals t=globals z),(f_equal memory End:memory t=memory z).
exact(conj D(conj Grow(conj W Park))).
- intros bs tx msg fence first.
apply(preserve_reservations_trans s z t);[apply(preserve_reservations_trans s u z)|].
+ exact(proj2(proj2(proj2 Pre)) _ _ _ _ _).
+ apply Pass.
+ exact(preserve_reservations_frame z t _ _ _ _ _ End).
Qed.
End Qz2fe8.

Module Qz2fe9.
Import Qz4a Qzd4.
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
Import Qz182f Qz1f47 Qz29cb Qz21f1 Qz492 Qz1 Qz131b Qz495 Qz2b4 Qz2b2 Qzde Qz1376 Qz1305 Qz1323 Qz18 Qz494 Qz1b6b Qz2fe8 Qz2fcb Qz2fca Qz2fc4 Qz1981 Qz1377 Qz5 Qz670 Qz134c Qz238b Qz159 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma pop_success_ready (s c:T) child ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->w2n child+280<=w2n ev ->has_word s(strlit "child")child ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
pop_ready s ev rec ->full_packet s ev rec ->
reserved_chain s bs tx msg fence first [(ev,rec)] ->reserved_log s bs tx msg fence first ev ->
evaluate(incorporate_success_call,s)=(None,c) ->
gas_cell c msg 32=gas_cell s msg 32 /\pop_ready c ev rec /\full_packet c ev rec /\
exists hp stop,heap_ptr_at s hp /\heap_ptr_at c stop /\w2n hp<=w2n stop<=scratchStart.
Proof.
intros M Fr Gap Ch I Ready Full Chain Space Run.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
destruct(success_heap_growth s c h M Ptr Al Limit Run)as(stop & H & _ & Span).
change(w2n h<=scratchStart)in Limit.
destruct(reserved_log_facts s bs pl rows n bo arr tx log builder msg fence first ev rec Fr Full FM ltac:(lia) Space)
as(Log & Base).
pose proof(protected_success_word s c child ev rec bs pl rows n bo arr tx log builder msg fence first [(ev,rec)]
Chain (or_introl eq_refl) Full M Fr Gap Ch I Log Base h old fresh warm L Run)as W.
split.
{ unfold gas_cell;apply W;left;left;left;left;right;right;left.
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split;[|split;[exact(returned_collection_full s c ev rec h child M Fr Gap (proj1(proj1 I)) Ch Ptr Limit Al Full Run)|exists h,stop;auto]].
refine(pop_ready_frame s c ev rec Ready (pre_keys incorporate_success_call s c None (proj1 M) ltac:(cbn;tauto) Run) _ _).
- intros i J;apply W;left;left;left;right;exists i;auto.
- apply W;left;left;now right.
Qed.

Lemma pop_returned_arm (s t:T) p child ev rec rest r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->w2n child+280<=w2n ev ->has_word s(strlit "child")child ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->pop_ready s ev rec ->full_packet s ev rec ->
reserved_chain s bs tx msg fence first ((ev,rec)::rest) ->reserved_log s bs tx msg fence first ev ->
(p=returned_message_arm \/p=successful_create_result) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
gas_cell t msg 32=gas_cell s msg 32 /\pop_paths s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Gap Ch I Low Room Ready Full (owns & R & Seg) Space Which Run Flow.
assert(Arms:exists tail,p=Seq incorporate_success_call tail /\(tail=cleanup_result \/tail=create_success_tail)).
{ destruct Which as[->| ->];[exists cleanup_result|exists create_success_tail];split;auto;reflexivity. }
destruct Arms as(tail & -> & Cases).
destruct(cleanup_step_then incorporate_success_call tail _ _ _
ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto)
(proj1 M) Run Flow)as(c & Merge & Tail).
assert(Chain:reserved_chain s bs tx msg fence first [(ev,rec)]).
{ exists owns;split;[exact R|];intros p q [Eq|[]];apply(Seg p q);now left. }
destruct(pop_success_ready s c child ev rec bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch I Ready Full Chain Space Merge)as(Target & (St & Fit & Log & Zero) & Fc & hp & top & Ptr & H & Span).
assert(Bound:forall p q,List.In(p,q)rest ->forall b len,relocated_segment s p b len ->w2n b+len<=w2n hp).
{ destruct R as(h & _ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
intros p q J b len L;exact(proj2(proj2(Bounds b len(proj1(Seg p q(or_intror J)b len L))))). }
assert(Old:pop_older s c rest).
{ intros p q J b len L a A;specialize(Bound p q J b len L);unfold contained_word in A.
exists top;split;[exact H|change(w2n heap_limit)with scratchStart;lia]. }
assert(Roof:forall p q,List.In(p,q)rest ->forall b len,relocated_segment s p b len ->w2n b+len<=scratchStart)
by(intros p q J b len L;specialize(Bound p q J b len L);lia).
pose proof(mapped_preserved _ _ _ _ Merge M)as Mc.
assert(Out:(forall a,w2n a+8<=w2n top ->memory t a=memory c a) /\pop_span s c t ev rest /\forall bs tx msg fence first,preserves_reservations c t bs tx msg fence first).
{ destruct Cases as[->| ->].
- exact(pop_message_result s c t cleanup_result ev rec rest r top (or_intror eq_refl)
Mc Fr Low Room St H (proj2 Span) Zero Fit Log Fc Old Roof Tail Flow).
- exact(pop_create_result s c t ev rec rest r top Mc Fr St H (proj2 Span) Fit Log Fc Old Roof Tail Flow). }
destruct Out as(Heap & End & Pass).
split.
{ pose proof R as(h & _ & _ & _ & P & _ & _ & _ & _ & _ & MF & FH & _).
unfold heap_ptr_at in P;rewrite Ptr in P;injection P as <-.
rewrite <-Target;unfold gas_cell;apply Heap;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
right;exists s,c,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Merge(conj _ (conj End(conj _ (Pass _ _ _ _ _)))))))).
- unfold pop_span;repeat split;intros;auto.
- intros X RX;exists X;auto.
Qed.
End Qz2fe9.

Module Qz2fea.
Import Qz1010.
Import Qz3e4.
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
Import asm.
Import panLang.
Import Qzd4 Qz1 Qz1e83 Qz467 Qz325 Qz148 Qzd7b Qzf2 Qz2dd Qz487 Qz81 Qz54 Qz6f5 Qz5.
Open Scope N_scope.


Local Opaque evaluate.


Import alignment.
Local Opaque guest_table.


Lemma decl_result_lexical_frame {F} root (start:state 64 F) key sh e q (s t:state 64 F) r:
r<>Error ->lreach root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->
exists x u,eval s e=Some x /\lreach root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\state_frame t=state_frame u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply lrs;[exact At|apply l_dec;assumption]|auto]].
Qed.
(* A continuing exit identifies the saved continuation by the value
   actually loaded into cur_cont. No memory frame over create_finish
   is needed just to determine this word. *)
Theorem resumed_creation_cut {F} (s t:state 64 F) child rec parent previous msg result :
code s=guest_table ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous (n2w 2) msg ->
evaluate(finish_body,s)=(Some result,t) ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous) ->
exists en mid,lreach finish_body s creation_finish_prefix en /\ state_frame en=state_frame s /\
has_word en(strlit "kind")(n2w 2) /\has_word en(strlit "child")child /\has_word en(strlit "msg")msg /\
evaluate(creation_finish_prefix,en)=(None,mid) /\
gas_cell mid rec 8=panSem.Word previous /\
exists u last,reached finish_body s finish_dispatch u /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
has_word u(strlit "child")child /\ has_word u(strlit "kind")(n2w 2) /\ has_word u(strlit "msg")msg /\
state_frame u=state_frame(switch_parent mid parent previous) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame t /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56).
Proof.
intros Code Flow Rec Child (Parent & Prev & Kind & Msg) E Out.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
pose proof(Qz1010.lr0 finish_body s) as Path.
destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ OK Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ OK Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ ok site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48 (load_cell_word s rec 48) Path OK.
read_saved_binding rec Body' 56 (load_cell_word s rec 56) Path OK.
read_saved_binding rec Body' 72 (load_cell_word s rec 72) Path OK.
read_saved_binding rec Body' 80 (load_cell_word s rec 80) Path OK.
do 1 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") (n2w 2) /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
assert(Site:lreach finish_body s creation_finish_prefix entry)by(exact(lrs _ _ _ _ _ _ Path (l_seql _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with creation_finish_prefix in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(creation_finish_prefix,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v & ->)|(v & ->)].
- exact(no_body_return_sound _ creation_prefix_returns _ _ _ Pre).
- exact(creation_prefix_avoids_evm entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).

pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) (seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:has_word mid(strlit "rec")rec) by(unfold has_word;rewrite(frame_slot_sound (strlit "rec") creation_finish_prefix eq_refl _ _ _ Pre I);exact Re).
assert(Pm:has_word mid(strlit "parent")parent) by(unfold has_word;rewrite(frame_slot_sound (strlit "parent") creation_finish_prefix eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_assignment_result _ _ _ rest mid _ _ OK After) as (u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit (seq_right_run _ _ _ _ SetEv)) as V1 end.
rewrite evaluate_eqn in SetEv;cbn [evaluate_body eval] in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _) in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(seq_assignment_result _ _ _ rest ps _ _ OK Next) as (d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1 (seq_right_run _ _ _ _ SetRec)) as V2 end.
rewrite evaluate_eqn in SetRec;cbn [evaluate_body] in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e) as [v|] eqn:Read in SetRec end;[|discriminate SetRec].

destruct(is_valid_value _ _ _ _) in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?last)=>
pose proof(proj2(finish_dispatch_globals ds last _ (eq_trans(evaluate_code_invariant _ _ _ _ Pre) Code) Dispatch))as G;
assert(DoneFrame:state_frame t=state_frame last)by congruence;pose proof(f_equal (@globals 64 _)DoneFrame:globals t=globals last)as DoneG;
rewrite DoneG,G in Out end.
cbn[set_kvar set_global set_globals globals]in Out;rewrite FLOOKUP_UPDATE in Out.
change(Some v=Some(ValWord previous))in Out;injection Out as ->.
split.
{ lazymatch type of Read with eval ?ps _=_=>
exact(read_cell_word _ _ _ _ (Qz1.increment_eval ps _ _ (n2w 8) Rm) Read) end. }
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold has_word;cbn[set_kvar set_global set_globals locals];
lazymatch goal with |- FLOOKUP _ ?key = _ =>
rewrite(frame_slot_sound key creation_finish_prefix eq_refl _ _ _ Pre I) end;
unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2fea.

Module Qz2feb.
Import Qz1010.
Import Qz6f5 Qz204f.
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
Import Qz2fea Qzd4 Qz1 Qz1884 Qz467 Qz325 Qz148 Qzf2 Qz8b1 Qz18 Qz487 Qz2ac Qz81 Qz54 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_switch_run {F}(en s:state 64 F) child rec parent prev (kind:word 64) message:=
(kind<>n2w 2 /\state_frame s=state_frame(switch_parent en parent prev) /\
has_word s(strlit "out_start")(load_table(memory en)rec 72) /\
has_word s(strlit "out_size")(load_table(memory en)rec 80)) \/
(kind=n2w 2 /\exists sn mid,
lreach Qz325.finish_body en creation_finish_prefix sn /\state_frame sn=state_frame en /\
has_word sn(strlit "kind")(n2w 2) /\has_word sn(strlit "child")child /\has_word sn(strlit "msg")message /\
evaluate(creation_finish_prefix,sn)=(None,mid) /\gas_cell mid rec 8=panSem.Word prev /\
state_frame s=state_frame(switch_parent mid parent prev)).

Lemma pop_switched_empty (x s:S) parent prev empty:
state_frame s=state_frame(switch_parent x parent prev) ->
FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty).
Proof.
intros E H;rewrite(f_equal globals E:globals s=globals(switch_parent x parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
Qed.

Lemma pop_switch (en z:S) child rec parent prev kind message result empty:
mapped en ->active_child en child ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev kind message ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
exists s last,reached Qz325.finish_body en finish_dispatch s /\
active_child s parent /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\
has_word s(strlit "child")child /\has_word s(strlit "kind")kind /\has_word s(strlit "msg")message /\
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\
pop_switch_run en s child rec parent prev kind message /\
evaluate(finish_dispatch,s)=(Some result,last) /\state_frame last=state_frame z.
Proof.
intros M A R Empty Link Flow Run Keep.
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(resumed_creation_cut en z child rec parent prev message result (proj1 M) Flow R A Link Run Keep)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Slot & s & last & At & Ev & Cur & C & Kind & Name & Frame & Call & End & _).
exists s,last;refine(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj _(conj _(conj Call End))))))))).
+ apply(pop_switched_empty mid s parent prev empty Frame).
rewrite(creation_prefix_empty sn mid None (proj1(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Path))) Body).
now rewrite(f_equal globals Eq:globals sn=globals en).
+ right;split;[reflexivity|exists sn,mid;auto 10].
- assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result OK R A Link NC Run)
as(s & last & At & Ev & Cur & C & Kind & Name & Frame & Call & End & _ & _ & _ & _ & Off & Size & _).
exists s,last;exact(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj
(pop_switched_empty en s parent prev empty Frame Empty)(conj (or_introl(conj NC (conj Frame (conj Off Size))))(conj Call End))))))))).
Qed.
End Qz2feb.

Module Qz2fec.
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
Import Qz21bc Qz182f Qz253d Qz1279 Qzd4 Qz1369 Qz487 Qz136c Qz54 Qz2fc4 Qz3ab Qz1377 Qz5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

(* The switch writes only ev and cur_cont. In particular no ownership
   hypothesis about the child is needed for either side of the merge. *)
Lemma switched_paths (en x v:T) child parent prev rest bs tx msg fence first:
state_frame x=state_frame(switch_parent en parent prev) ->
pop_paths x v child parent prev rest bs tx msg fence first ->
pop_paths en v child parent prev rest bs tx msg fence first.
Proof.
intros Frame Paths.
assert(Mem:memory x=memory en)by exact(f_equal memory Frame).
assert(Dom:memaddrs x=memaddrs en)by exact(f_equal memaddrs Frame).
assert(Hp:forall low,allocated_through low(globals en) ->allocated_through low(globals x)).
{ intros low (h & Ptr & Bound);exists h;split;[|exact Bound].
rewrite(f_equal globals Frame:globals x=globals(switch_parent en parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr. }
assert(Region:forall t,preserves_regions x t bs tx msg fence first ->preserves_regions en t bs tx msg fence first).
{ intros t Pass owns Rt;apply Pass.
apply(preserve_reservations_frame _ _ bs tx msg fence first Frame).
exact(proj1(switch_keeps_reservations en parent prev bs tx msg fence first)owns Rt). }
assert(Rel:forall p b len,relocated_segment en p b len ->relocated_segment x p b len).
{ unfold relocated_segment,gas_cell;now rewrite Mem. }
assert(Span:forall u,pop_span x x u parent rest ->pop_span en en u parent rest).
{ intros u (D & Grow & Words & Park).
refine(conj(eq_trans D Dom)(conj(fun l A=>Grow l(Hp l A))(conj _ _))).
- intros q Q;rewrite <-Mem;apply Words.
unfold owned_packet_cell,deletion_log_cells,bounded_deletion_cell,gas_cell;now rewrite Mem.
- intros p r I b len L q Q;rewrite <-Mem;exact(Park p r I b len (Rel p b len L) q Q). }
destruct Paths as[(H & R)|(u & z & pl & rows & n & bo & arr & log & builder & M & C & Idx & Run & H & (D & G & W & P) & R & Pass)].
- left;exact(conj(Span v H)(Region v R)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj C(conj Idx(conj Run(conj(Span u H)(conj _ (conj(Region u R)Pass))))))).
exact(conj D(conj G(conj W(fun p r I b len L=>P p r I b len (Rel p b len L))))).
Qed.
End Qz2fec.

Module Qz2fed.
Import Qz2fe6.
Import Qz2fe7.
Import Qz2fcd.
Import Qz3b9.
Import Qz29c6 Qz29c7.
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
Import Qz188e Qz21bc Qz1f47 Qz1ea2 Qzf0c Qzd4 Qz1 Qz495 Qzde Qz1376 Qz8b1 Qz18 Qz487 Qz494 Qz12fe Qze6f Qz48c Qz54 Qz2fcb Qz2fe5 Qz2fc5 Qz2fe9 Qz2fcc Qz2fc4 Qz2feb Qz2fec Qz71b Qz1981 Qz1377 Qzf0d Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition pop_arm_inputs {F}(en x:state 64 F) (kind:word 64) (p:prog 64)
child parent prev (rest:list(word 64*word 64)) bs tx msg fence first:=
kind=n2w 2 ->exists mid,state_frame x=state_frame(switch_parent mid parent prev) /\
gas_cell mid msg 32=gas_cell en msg 32 /\
deposit_effect en mid child parent prev rest bs tx msg fence first /\
((p=failed_message_arm /\rollback_ready mid child /\child_message_links mid child msg) \/
((p=returned_message_arm \/p=successful_create_result) /\pop_handles x bs tx msg fence first)).

Lemma selected_arm_paths (en s x v:S) child rec parent prev rest bs tx msg fence first kind message empty p o:
mapped x ->frame_record child ->frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
pop_switch_run en s child rec parent prev kind message ->state_frame x=state_frame s ->
has_word x(strlit "child")child ->parent_output_state en parent ->message_support en child parent ->
(p=failed_message_arm \/p=returned_message_arm \/p=successful_create_result) ->
evaluate(p,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
parent_push_fits en parent ->return_log en parent prev ->full_packet en parent prev ->
pop_resources en parent prev rest bs tx msg fence first ->pop_roots en bs tx msg fence first ->
child_message_links en child msg ->
(forall u:S,state_frame u=state_frame(switch_parent en parent prev) ->pop_handles u bs tx msg fence first) ->
pop_arm_inputs en x kind p child parent prev rest bs tx msg fence first ->
gas_cell v msg 32=gas_cell en msg 32 /\pop_paths en v child parent prev rest bs tx msg fence first.
Proof.
intros M Fc Fr Gap Low Room Ev Cur E Switch Eq Ch Out Support Which Run Flow
Fit0 Log0 Full0 Resources Roots Child0 Handles0 Create.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(Middle:exists mid,state_frame x=state_frame(switch_parent mid parent prev) /\
gas_cell mid msg 32=gas_cell en msg 32 /\
deposit_effect en mid child parent prev rest bs tx msg fence first /\
((p=failed_message_arm /\rollback_ready mid child /\child_message_links mid child msg) \/
((p=returned_message_arm \/p=successful_create_result) /\pop_handles x bs tx msg fence first))).
{ destruct Switch as[(_ & A & _)|(K & _)];[|exact(Create K)].
exists en;split;[exact(eq_trans Eq A)|split;[reflexivity|]].
split.
- split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+ split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+ split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- destruct Which as[F|Gd];[left;exact(conj F(conj(proj1 Support)Child0))|right;exact(conj Gd(Handles0 x (eq_trans Eq A)))]. }
destruct Middle as(mid & Sw & Target & Effect & Arms).
destruct(switched_deposit_parent en mid x child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw
Out Fit0 Log0 Resources Roots)as(Fit & Log & Full & Pl & Zero & (Chain & Space) & Owned).
assert(Ready:pop_ready x parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold active_child in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold active_child;now rewrite G. }
assert(Body:gas_cell v msg 32=gas_cell x msg 32 /\pop_paths x v child parent prev rest bs tx msg fence first).
{ destruct Arms as[(Bad & R & L)|(Good & Success)].
- pose proof(child_message_links_frame mid x child msg (f_equal memory Sw) L)as Links.
pose proof(rollback_ready_frame mid x child (f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)as Rdy.
pose proof Owned as(_ & (hp & _ & _ & _ & Ptr & _ & Hi & _) & _).
subst p;exact(failed_pop_owned x v child parent prev rest o hp bs tx msg fence first
M Fr Low Room Ptr Hi Ready Full Ch Fc Rdy Links Owned Run Flow).
- destruct Success as(pl & rows & n & bo & arr & log & builder & H).
exact(pop_returned_arm x v p child parent prev rest o bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch (conj(proj1 Ready)H) Low Room Ready Full Chain Space Good Run Flow). }
destruct Body as(Final & Body).
split;[rewrite Final,<-Target;unfold gas_cell;now rewrite(f_equal memory Sw:memory x=memory mid)|].
exact(transfer_pop_paths en mid v child parent prev rest bs tx msg fence first (proj1(proj2 Effect))
(switched_paths mid x v child parent prev rest bs tx msg fence first Sw Body)).
Qed.
End Qz2fed.

Module Qz2fee.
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
Import Qz2b5 Qz2b4 Qz4a Qzde Qz2c8 Qz17b Qz8b1 Qz18 Qz81 Qz2fc7 Qz170f Qz5 Qz1314 Qz17a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_pop_tail (s t:S) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(cleanup_release,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros M Fe Ev Run.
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
refine(pop_tail_keys s t ev rec Dom Be _ _).
- intros k I;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ I) s t _ (proj1 M) Run).
- intros a A;apply HK;destruct A as[H|[H|[->| ->]]];try rewrite Off by lia;lia.
Qed.

Lemma copy_pop_tail (s t:S) ev rec:
mapped s ->w2n rec+104<=w2n ev ->selected_output_range s scratchStart (w2n rec) ->
evaluate(cleanup_copy,s)=(None,t) ->frame_record ev ->pop_tail s t ev rec.
Proof.
intros M Gap Range Run (_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
refine(pop_tail_keys s t ev rec Dom Be _ _).
- intros k I;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ I) s t _ (proj1 M) Run).
- assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
intros a A;apply(selected_copy_frame s t scratchStart (w2n rec)(proj1 M)End Range Run).
destruct A as[H|[H|[->| ->]]];try rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2fee.

Module Qz2fef.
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
Import Qz291a Qzd4 Qz492 Qz17c Qz1 Qz495 Qz3e4 Qz325 Qz148 Qz2b4 Qz2b2 Qzde Qz8b1 Qz48a Qz18 Qz494 Qz48c Qz81 Qz54 Qz2fc6 Qz2fee Qz2fc7 Qz5 Qz489 Qz1314 Qzf0.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Only the selected accounting arm needs a packet-specific argument.
   The optional output copy and release use the same tail as the catch. *)
Theorem pop_dispatch_arm (en s last:S) result parent prev kind child empty:
mapped s ->active_child s parent ->
has_word s(strlit "kind")kind ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
reached Qz325.finish_body en finish_dispatch s ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(kind<>n2w 2 ->forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)) ->
exists p x v o,state_frame x=state_frame s /\has_word x(strlit "child")child /\
((kind=n2w 2 /\((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result))) \/
(kind<>n2w 2 /\x=s /\(p=failed_message_arm \/p=returned_message_arm))) /\
reached Qz325.finish_body en p x /\evaluate(p,x)=(o,v) /\
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\
pop_tail v last parent prev.
Proof.
intros M A K Child Empty At Fr Low Gap Result Dispatch Range.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }

assert(Tail:pop_tail t last parent prev).
{ destruct Cases as[(-> & Release & _)|(_ & -> & _)].
- assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(release_pop_tail t last parent prev _ (mapped_preserved _ _ _ _ Prefix M) Fr Ev Release).
- exact(catch_tail last last parent prev Fr Low Gap (pop_catch_frame last last parent prev eq_refl)). }
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(creation_arm_at Qz325.finish_body en s t child empty r At K Child Empty Run Flow)
as(p & v & C & CasesP & Site & Arm & Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj(or_introl(conj eq_refl CasesP))(conj Site(conj Arm(conj Flow _)))))).
exact(pop_tail_join v t last parent prev (catch_tail v t parent prev Fr Low Gap (pop_catch_frame v t parent prev Frame)) Tail).
- specialize(Range NC).
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=failed_message_arm \/p=returned_message_arm) /\reached Qz325.finish_body en p s /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists failed_message_arm;split;[now left|];split;assumption.
- exists returned_message_arm;split;[now right|];split;assumption. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
+ injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u (Some q) Pick Flow)as(p & Which & Site & Arm).

exists p,s,u,(Some q);refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj Flow _)))))).
exact(Tail).
+ destruct(Transfer u None Pick (or_introl eq_refl))as(p & Which & Site & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run). }
exists p,s,u,None;refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj (or_introl eq_refl) _)))))).
exact(pop_tail_join u t last parent prev (copy_pop_tail u t parent prev (mapped_preserved _ _ _ _ Pick M) Gap (Range p u Which Arm) Run Fr) Tail).
Qed.
End Qz2fef.

Module Qz2ff0.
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
Import Qz184b Qz1f4d Qzd4 Qz17c Qz1 Qz3e4 Qz4a Qzde Qz3d1 Qz8b1 Qz2dd Qz378 Qz18 Qz487 Qz494 Qz48c Qz54 Qz6f5 Qz1b6c Qz5 Qz1314 Qz3b9 Qz12c1 Qz1349 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example arms_keep_ev:keeps_key(strlit "ev")leaves_active failed_message_arm=true /\keeps_key(strlit "ev")leaves_active returned_message_arm=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition output_packet {F}(en:state 64 F) parent prev rec:=
buffer_below_rec en parent prev /\
(load_table(memory en)rec 80=n2w 0 \/
w2n(load_table(memory en)rec 72)+w2n(load_table(memory en)rec 80)<=w2n(load_table(memory en)parent 32)).

Lemma output_at_entry {F}(start x en:state 64 F) child rec parent prev rest:
banked_buffer_head start x ->current_chain x child rec ((parent,prev)::rest) ->
holds(suspended_output parent rec)(memory x) ->scratchStart<=w2n rec ->
frame_record parent ->epilogue_protected x en ->output_packet en parent prev rec.
Proof.
intros(c & r & fs & root & stack & Ex & Nested & Chain & _ & _ & _ & upper & Ptr & Buffers)
(A & B & Ch) (_ & _ & Window) Low Fr (High & _).
pose proof(proj1 Ex)as(E & R & _).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
destruct(parked_buffers_pop _ _ _ _ _ _ _ Buffers)as(Lo & Size & Fit & Top & _).
destruct Ex as((_ & _ & _ & base & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & _ & P & _ & Le & End) & _).
rewrite P in Ptr;injection Ptr as <-.
inversion Nested as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Fr as(Floor & Roof & _).
change scratchEnd with 2965299200 in Roof.
destruct Fc as(_ & ChildEnd & _);change scratchEnd with 2965299200 in ChildEnd.
change(w2n heap_limit)with scratchStart in High.
assert(Keep:forall p i,(p=parent \/p=rec) ->i<=80 ->
load_table(memory en)p i=load_table(memory x)p i).
{ intros p i H I;unfold load_table;rewrite High;[reflexivity|].
destruct H as[->| ->];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold output_packet,buffer_below_rec;rewrite !Keep by (auto || lia);split;[lia|exact Window].
Qed.

Lemma output_after_arm {F}(en s v:state 64 F) parent prev rec p:
mapped s ->frame_record parent ->active_child s parent ->
output_packet en parent prev rec ->state_frame s=state_frame(switch_parent en parent prev) ->
has_word s(strlit "out_start")(load_table(memory en)rec 72) ->
has_word s(strlit "out_size")(load_table(memory en)rec 80) ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,s)=(None,v) ->
(forall i,buffer_offset i ->gas_cell v parent i=gas_cell s parent i) ->
selected_output_range v scratchStart(w2n prev).
Proof.
intros M Fr Act (Below & Window) Eq Off Size Which Arm Bv.
assert(Mem:memory s=memory en)by exact(f_equal (@memory _ _) Eq).
assert(Fields:forall i,buffer_offset i ->gas_cell v parent i=gas_cell en parent i)
by(intros i I;rewrite(Bv i I);unfold gas_cell;now rewrite Mem).
pose proof(mapped_preserved _ _ _ _ Arm M)as Mv.
assert(Ev:active_child v parent).
{ unfold active_child in *;rewrite<-Act.
destruct Which as[->| ->];[exact(run_keeps_key _ _ (proj1 active_writer_table)(failed_message_arm,s)(proj1 M)(proj1 arms_keep_ev)None v Arm)
|exact(run_keeps_key _ _ (proj1 active_writer_table)(returned_message_arm,s)(proj1 M)(proj2 arms_keep_ev)None v Arm)]. }
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key Keys;refine(frame_slot_sound key p _ s v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(arm_exit_copy_range v parent prev (load_table(memory en)rec 80) (load_table(memory en)rec 72) Mv Fr Ev(buffer_below_transfer en v parent prev Fields Below)).
+ unfold has_word;rewrite Words by auto;exact Size.
+ unfold has_word;rewrite Words by auto;exact Off.

+ destruct Window as[Z|Fit];[now left|right;right].
unfold load_table;unfold gas_cell in Fields;rewrite Fields by(unfold buffer_offset;auto);exact Fit.
Qed.
End Qz2ff0.

Module Qz2ff1.
Import Qz1010.
Import Qz2fdf Qz2fe2 Qz1377 Qz670 Qz21bc Qz22e7.
Import Qz2fe6 Qz1ea2 Qz467.
Import Qz2fe7 Qzf0c Qz487.
Import Qz2fcd.
Import Qz71b Qz29c6 Qz1376.
Import Qz2fed.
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
Import Qz1b6d Qzd4 Qz1 Qz495 Qz325 Qz148 Qzf2 Qzde Qz3d1 Qz8b1 Qz18 Qz494 Qz48c Qz2ac Qz81 Qz54 Qz2fc6 Qz2fef Qz2fe5 Qz2ff0 Qz2fc4 Qz2feb Qz2fc7 Qz5 Qz1314.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_account_sites {F}(en z:state 64 F) child rec parent prev rest bs tx msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach Qz325.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid rec 8=panSem.Word prev ->
gas_cell mid msg 32=gas_cell en msg 32 /\
(deposit_high en mid child /\
preserves_regions en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory mid a=memory en a)) /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->child_message_links mid child msg) /\
(gas_cell mid child 160=panSem.Word(n2w 0) ->caller_table_links mid).

Lemma pop_account_path (en z:S) child rec parent prev rest bs tx msg fence first result empty:
mapped en ->current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
frame_record child ->w2n child+280<=w2n parent ->parent_output_state en parent ->message_support en child parent ->
parent_push_fits en parent ->return_log en parent prev ->full_packet en parent prev ->
pop_resources en parent prev rest bs tx msg fence first ->pop_roots en bs tx msg fence first ->
child_message_links en child msg ->
(forall u:S,state_frame u=state_frame(switch_parent en parent prev) ->pop_handles u bs tx msg fence first) ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->
frame_record p /\w2n child+280<=w2n r /\full_packet en p r) ->
(forall mid: S,preserves_regions en mid bs tx msg fence first ->caller_table_links mid ->
forall u:S,state_frame u=state_frame(switch_parent mid parent prev) ->pop_handles u bs tx msg fence first) ->
(forall sn mid,lreach Qz325.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child) ->
output_packet en parent prev rec ->
pop_account_sites en z child rec parent prev rest bs tx msg fence first ->
exists v,(gas_cell v msg 32=gas_cell en msg 32 /\pop_paths en v child parent prev rest bs tx msg fence first) /\pop_tail v z parent prev.
Proof.
intros M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Handles0 Pack Lookup Restore Output Sites.
pose proof Chain as(A & R & Sp).
assert(Link:exists kind message,frame_link en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail & Eq);injection Eq as <- <- <-;exists k,m;exact Saved. }
destruct Link as(kind & message & Link).
destruct(pop_switch en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)
as(s & last & At & Ev & Cur & Ch & K & Msg & E & Switch & Call & End).
assert(Window:kind<>n2w 2 ->forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_ & Eq & Off & Size)|(Bad & _)];[|contradiction].
exact(output_after_arm en s v parent prev rec p (path_mapped _ _ _ _ M At) Fr Ev Output Eq Off Size
Which Done (message_output_fields en s v child parent prev p empty M (path_mapped _ _ _ _ M At) At Fc Fr ltac:(lia) Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(pop_dispatch_arm en s last result parent prev kind child empty (path_mapped _ _ _ _ M At)
Ev K Ch E At Fr Low Gap Flow Call Window)as(p & x & v & o & Eq & C & CaseP & Path & Body & Out & Tail).
assert(Which:p=failed_message_arm \/p=returned_message_arm \/p=successful_create_result)by tauto.
exists v;split.
{ exact(selected_arm_paths en s x v child rec parent prev rest bs tx msg fence first kind message empty p o
(path_mapped _ _ _ _ M Path) Fc Fr Above Low Gap Ev Cur E Switch Eq C ParentOut Support Which Body Out Fit Log Full Resources Roots Child0 Handles0
ltac:(intro Two;subst kind;
destruct Switch as[(Ne & _)|(_ & sn & mid & Path0 & F & K0 & Ch0 & Msg0 & Pre & Saved & Sw)];
[exact(False_rect _ (Ne eq_refl))|];
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)
as(Target & (High & Pass & Park) & Fail & Success);
destruct(deposit_prefix_growth en sn mid M F Pre)as(Dom & Grow);
pose proof(conj High (deposit_packet_frame en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park))as Effect;
exists mid;split;[exact(eq_trans Eq Sw)|split;[exact Target|split;[exact Effect|]]];
assert(E160:gas_cell s child 160=gas_cell mid child 160)by(unfold gas_cell;now rewrite(f_equal memory Sw:memory s=memory mid));
destruct CaseP as[(_ & [(NZ & Bad)|(Zero & Good)])|(Ne & _)];
[left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite <-E160]]
|right;split;[now right|apply (Lookup mid Pass);[apply Success;now rewrite <-E160|exact(eq_trans Eq Sw)]]
|exact(False_rect _ (Ne eq_refl))])). }
exact(pop_tail_join v last z parent prev Tail
(catch_tail last z parent prev Fr Low Gap (pop_catch_frame last z parent prev (eq_sym End)))).
Qed.
End Qz2ff1.

Module Qz2ff2.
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
Import Qz2342 Qz2343 Qz2344 Qzf0c Qzd4 Qz4a Qzde Qz2348 Qz1828 Qzf0d Qz5 Qz670 Qz159 Qz22e7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma recovery_held (s t:T) child bs tx msg fence first owns:
frame_record child ->recovery_change s t child ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len,owns b len ->forall a,contained_word b len a ->memory t a=memory s a) /\
(caller_table_links s ->caller_table_links t) /\
(child_message_links s child msg ->child_message_links t child msg).
Proof.
intros Fc Change R.
pose proof Change as(G & D & B & Outside).
pose proof(recovery_low _ _ _ Fc Change)as W.
pose proof R as(h & _ & _ & _ & H & Al & Max & _ & _ & _ & Msg & Top & _ & _ & _ & _ & _ & _ & _ & Fit).
split;[exact(runtime_tables_heap_frame s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G) W)|].
change(w2n h<=scratchStart)in Max.
split.
- intros b len O a (_ & End);destruct(Fit _ _ O)as(_ & _ & Bound);apply W;lia.
- split.
+ refine(payment_runtime_frame s t bs tx msg fence first owns h h R _).
constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|intros;apply W;lia].
+ assert(Safe:recovery_safe s t child)by(split;[intros a _ Out;exact(Outside a Out)|intros;now rewrite G]).
refine(recovery_links s t child child Safe Fc (or_introl eq_refl) msg _).
intros i I;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qz2ff2.

Module Qz2ff3.
Import Qz2f6e Qzf0c.
Import Qz8c Qzd4 Qz2339 Qz8b1.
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
Import Qz22e9 Qz1833 Qz2011 Qz182f Qz184b Qz8b7 Qz46d Qz1 Qz1e6f Qz167f Qz167c Qz167d Qzde Qz3d1 Qz1ba Qz18 Qz1b67 Qz54 Qz2485 Qz248c Qz2fc5 Qz2fc4 Qz1377 Qz11fb Qz5 Qz159 Qz22e7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma pop_restore_started (e last:T):
witer journal_guard journal_body e last ->
last=e \/exists snap count,has_word e(strlit "snap")snap /\
FLOOKUP(globals e)journal_key=Some(ValWord count) /\w2n snap<w2n count.
Proof.
induction 1 as[|w v r u Path IH Guard Nonzero Tick Body Flow];[now left|].
right;destruct IH as[->|Done];[exact(journal_guard_live e v Guard Nonzero)|exact Done].
Qed.

Theorem pop_epilogue_call (start x mid ep en:T) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->current_chain x child rec ((parent,prev)::rest) ->
packet_full_head start x ->packet_owner x bs tx msg fence first ->
frame_record parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->frame_record p) ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
state_frame mid=state_frame x ->
evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->
(forall snap count,gas_cell x child 160<>panSem.Word(n2w 0) ->
gas_cell x rec 24=panSem.Word snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment x p b len ->
journal_separated x tx log b len)) ->
gas_cell en msg 32=gas_cell x msg 32 /\caller_table_links en /\
preserves_reservations x en bs tx msg fence first /\
(frame_record child ->child_message_links x child msg ->child_message_links en child msg) /\
epilogue_protected x en /\
pop_transfer x en parent prev rest bs tx msg fence first.
Proof.
intros M C Full Own Fr Low Older Links Bounds Mid Call End Seed.
assert(Frame:state_frame en=state_frame x ->gas_cell en msg 32=gas_cell x msg 32 /\caller_table_links en /\
preserves_reservations x en bs tx msg fence first /\
(frame_record child ->child_message_links x child msg ->child_message_links en child msg) /\
epilogue_protected x en /\
pop_transfer x en parent prev rest bs tx msg fence first).
{ intro Eq;split;[unfold gas_cell;now rewrite(f_equal memory Eq:memory en=memory x)|].
split;[exact(caller_table_links_frame x en Eq Links)|].
split;[exact(preserve_reservations_frame x en _ _ _ _ _ Eq)|].
split;[intros _;exact(child_message_links_frame x en child msg (f_equal memory Eq))|].
split;[exact(epilogue_frame x en Eq)|].
destruct(proj2 Full _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
refine(pop_epilogue_transfer x en parent prev rest bs tx msg fence first Fr Low
(Packets parent prev (or_introl eq_refl)) (fun p r I=>Packets p r (or_intror I)) Older
(epilogue_frame x en Eq)(preserve_reservations_frame x en _ _ _ _ _ Eq) _).
intros p r Old b len Part q Cell;now rewrite(f_equal memory Eq:memory en=memory x). }
assert(Mm:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
destruct(classical_dec(gas_cell x child 160=panSem.Word(n2w 0)))as[Success|FailFlag].
{ assert(Act:active_child mid child)by(unfold active_child;rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1 C)).
assert(Flag:gas_cell mid child 160=panSem.Word(n2w 0))by(unfold gas_cell;rewrite(f_equal memory Mid:memory mid=memory x);exact Success).
apply Frame;rewrite End,(payment_clean_epilogue mid ep child (proj1 Mm) Act Flag Call);exact Mid. }
destruct(epilogue_exit mid ep (proj1 Mm) Call)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- apply Frame;now rewrite End,Eq,Mid.
- assert(Xe:state_frame e=state_frame x)by(now rewrite Fe,Mid).
assert(Ye:state_frame en=state_frame last)by(now rewrite End,Fl).
destruct(pop_restore_started e last W)as[Eq|(snap & count & S & N & Lt)].
+ apply Frame;now rewrite Ye,Eq,Xe.
+ unfold has_word in Snap,S;rewrite Snap in S;injection S as <-.
change(eval mid restore_arg=Some(ValWord sw))in Arg.
rewrite(f_equal globals Xe:globals e=globals x)in N.
assert(Cur:FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec))
by(rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1(proj2 C))).
pose proof(read_cell_word _ _ _ _ (gas_address_eval mid _ rec 24 Cur) Arg)as Slot.
rewrite(f_equal memory Mid:memory mid=memory x)in Slot.
destruct(Seed sw count FailFlag Slot N Lt)as((address & Live) & Sep).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Xe Links) Bounds
(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live) W)
as(_ & LastLinks & High & Move & Groups).
split.
{ rewrite <-(f_equal(fun a=>gas_cell a msg 32) Xe:gas_cell e msg 32=gas_cell x msg 32).
rewrite(f_equal(fun a=>gas_cell a msg 32) Ye:gas_cell en msg 32=gas_cell last msg 32).
exact(journal_message_words e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first
(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live) Groups 32 ltac:(lia)). }
split;[exact(caller_table_links_frame last en Ye LastLinks)|].
split;[exact(preserve_reservations_trans x e en _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Xe)
(preserve_reservations_trans e last en _ _ _ _ _ Move (preserve_reservations_frame last en _ _ _ _ _ Ye)))|].
split.
{ intros Fc L;apply(child_message_links_frame last en child msg (f_equal memory Ye)).
exact(journal_message_links e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first child
(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live) High Groups Fc
(child_message_links_frame x e child msg (f_equal memory Xe) L)). }
split;[exact(epilogue_trans x e en (epilogue_frame x e Xe)(epilogue_trans e last en High (epilogue_frame last en Ye)))|].
refine(pop_journal_transfer start x en child rec parent prev rest bs tx msg fence first log C Full Own Fr Low Older
(epilogue_trans x e en (epilogue_frame x e Xe)(epilogue_trans e last en High (epilogue_frame last en Ye)))
(preserve_reservations_trans x e en _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Xe)
(preserve_reservations_trans e last en _ _ _ _ _ Move (preserve_reservations_frame last en _ _ _ _ _ Ye))) _ _).
* apply(pass_end x last en log Ye).
intros b len extra Lo Size Fit Gr.
assert(Bound:forall h,heap_ptr_at e h ->w2n b+len<=w2n h).
{ intros h P;apply Fit;unfold heap_ptr_at in P;now rewrite(f_equal globals Xe:globals e=globals x)in P. }
destruct(Groups b len extra Lo Size Bound (Qz1833.group_frame x e _ _ _ _ Xe Gr))as(G & Keep).
split;[exact G|intros q Q;rewrite(Keep q Q);now rewrite(f_equal memory Xe:memory e=memory x)].
* intros p r Old b len Part.
destruct Live as(rn & prior & L & R).
destruct Own as(owns & Rt & Seg).
exact(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn (ex_intro _ L R)) Rt
(Seg child rec _ C p r (or_intror Old) b len (or_introl Part)) (Sep p r Old b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad)).
Qed.
End Qz2ff3.

Module Qz2ff4.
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
Import Qz22e9 Qz2542 Qz1833 Qz2011 Qz182f Qz184b Qz29bc Qz8b7 Qzf0c Qzd4 Qz1 Qz1e6f Qz467 Qz167d Qz1684 Qzde Qz1ba Qz18 Qz54 Qz2485 Qz2ff3 Qz2f6e Qz1981 Qz1377 Qz11fb Qz5 Qz159 Qz22e7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qzf0d Qz670.
Lemma replay_parked_words (origin x e last y:T) bs pl rows n bo arr tx log buf address msg fence first (frames:list(word 64*word 64)):
state_frame e=state_frame x ->state_frame y=state_frame last ->
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first ->
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->owns b len) ->
group_pass e last log ->
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->journal_separated x tx log b len) ->
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->
forall q,contained_word b len q ->memory y q=memory x q.
Proof.
intros Xe Ye Live (owns & R & Seg) Groups Sep p r I b len Part.
pose proof(Seg p r I b len Part)as O.
destruct(rollback_live_some_p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior & L).
pose proof(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False) L R O (Sep p r I b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len O)as(Base & Size & Roof).
assert(Bound:forall hp,heap_ptr_at e hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold heap_ptr_at in H;rewrite(f_equal globals Xe:globals e=globals x),Ptr in H;injection H as <-;exact Roof. }
intros q Cell.
rewrite(f_equal memory Ye:memory y=memory last).
rewrite(proj2(Groups b len _ Base Size Bound (Qz1833.group_frame x e _ _ _ _ Xe G)) q Cell).
now rewrite(f_equal memory Xe:memory e=memory x).
Qed.

Lemma deposit_replay (origin x y:T) child bs pl rows n bo arr tx log buf msg fence first floor (frames:list(word 64*word 64)):
mapped x ->frame_record child ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
child_message_links x child msg -> (exists owns,runtime_tables_owning x bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->owns b len) ->
(exists e last,state_frame e=state_frame x /\witer journal_guard journal_body e last /\state_frame y=state_frame last) ->
(forall e last snap count,state_frame e=state_frame x ->witer journal_guard journal_body e last ->
state_frame y=state_frame last ->has_word e(strlit "snap")snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->journal_separated x tx log b len) ->
gas_cell y msg 32=gas_cell x msg 32 /\epilogue_protected x y /\preserves_reservations x y bs tx msg fence first /\
child_message_links y child msg /\(forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->forall q,contained_word b len q ->memory y q=memory x q).
Proof.
intros M Fc Links Bounds Ch Res (e & last & Xe & W & Ye) Seed.
destruct(pop_restore_started e last W)as[Same|(snap & count & S & N & Lt)].
- assert(F:state_frame y=state_frame x)by(now rewrite Ye,Same,Xe).
split;[unfold gas_cell;now rewrite(f_equal memory F:memory y=memory x)|].
refine(conj(epilogue_frame x y F)(conj(preserve_reservations_frame x y _ _ _ _ _ F)
(conj(child_message_links_frame x y child msg (f_equal memory F)Ch)_))).
intros p r Old b len Part q Cell;now rewrite(f_equal memory F:memory y=memory x).
- rewrite(f_equal globals Xe:globals e=globals x)in N.
destruct(Seed e last snap count Xe W Ye S N Lt)as((address & Live) & Sep).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
pose proof(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Xe Links) Bounds Le W)as(_ & _ & High & Move & Groups).
split.
{ rewrite <-(f_equal(fun a=>gas_cell a msg 32) Xe:gas_cell e msg 32=gas_cell x msg 32).
rewrite(f_equal(fun a=>gas_cell a msg 32) Ye:gas_cell y msg 32=gas_cell last msg 32).
exact(journal_message_words e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first Le Groups 32 ltac:(lia)). }
split;[exact(epilogue_trans x e y (epilogue_frame x e Xe)(epilogue_trans e last y High (epilogue_frame last y Ye)))|].
split;[exact(preserve_reservations_trans x e y _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Xe)
(preserve_reservations_trans e last y _ _ _ _ _ Move (preserve_reservations_frame last y _ _ _ _ _ Ye)))|].
split.
+ apply(child_message_links_frame last y child msg (f_equal memory Ye)).
exact(journal_message_links e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first child
Le High Groups Fc (child_message_links_frame x e child msg (f_equal memory Xe) Ch)).
+ exact(replay_parked_words origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames Xe Ye Live Res Groups Sep).
Qed.

Lemma failed_deposit_replay (x sn y:T) child bs pl rows n bo arr tx log buf msg fence first floor (frames:list(word 64*word 64)):
mapped x ->frame_record child ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
child_message_links x child msg ->reserved_chain x bs tx msg fence first frames ->
state_frame sn=state_frame x ->has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->
gas_cell x child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,sn)=(None,y) ->
(forall e last snap count,state_frame e=state_frame x ->witer journal_guard journal_body e last ->
state_frame y=state_frame last ->has_word e(strlit "snap")snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment x p b len ->journal_separated x tx log b len) ->
gas_cell y msg 32=gas_cell x msg 32 /\epilogue_protected x y /\preserves_reservations x y bs tx msg fence first /\
child_message_links y child msg /\(forall p r,List.In(p,r)frames ->parked_words x y p).
Proof.
intros M Fc Links Bounds Ch Res Eq K C NZ Run Seed.
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Err:gas_cell sn child 160<>panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(failed_replay_path sn y child Ms K C Err Run)as(e & last & Fe & W & Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct Res as(owns & R & Seg).
exact(deposit_replay x x y child bs pl rows n bo arr tx log buf msg fence first floor frames
M Fc Links Bounds Ch
(ex_intro _ owns (conj R (fun p r I b len Part=>proj1(Seg p r I b len Part))))
(ex_intro _ e (ex_intro _ last (conj Xe(conj W Ye)))) Seed).
Qed.
End Qz2ff4.

Module Qz2ff5.
Import Qz4f.
Import Qz4a Qz2342.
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
Import Qz2342 Qz2341 Qz2011 Qz2343 Qz2344 Qz182f Qz29bc Qz8b7 Qzf0c Qzd4 Qz3 Qz1 Qz1e83 Qz1e6f Qz2340 Qz499 Qz493 Qz167d Qzde Qz8b1 Qz2dd Qz1ba Qz18 Qz54 Qz2fdf Qz2ff2 Qz2ff4 Qz1981 Qz1377 Qz11fb Qz5 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem caught_deposit_regions (s en z h last t:T) child err empty bs pl rows n bo arr tx log buf msg fence first floor frames:
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
child_message_links s child msg ->reserved_chain s bs tx msg fence first frames ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
(forall u,evaluate(failed_create_restore,h)=(None,u) ->evaluate(recovery_suffix,u)=(None,last) ->
forall e w snap count,state_frame e=state_frame h ->witer journal_guard journal_body e w ->
state_frame u=state_frame w ->has_word e(strlit "snap")snap ->
FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live h bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment s p b len ->journal_separated h tx log b len) ->
gas_cell t msg 32=gas_cell s msg 32 /\deposit_high s t child /\preserves_reservations s t bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->parked_words s t p) /\
gas_cell t child 160<>panSem.Word(n2w 0) /\child_message_links t child msg.
Proof.
intros M Fr Act Empty Links Bounds Ch (owns & R & Seg) Pre Run Caught Err Handler End Seed.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(recovery_held s h child bs tx msg fence first owns Fr Fee R)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).

destruct(deposit_replay s h u child bs pl rows n bo arr tx log buf msg fence first floor frames
Mh Fr (Lh Links) Bounds (Chh Ch)
(ex_intro _ owns (conj Rh (fun p r I b len Part=>proj1(Seg p r I b len Part))))
(handler_replay_path h u Mh Restore)(Seed u Restore Tail))as(Target & High & Move & Child & Park).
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

destruct(recovery_held u t child bs tx msg fence first owns Fr Change (Move owns Rh))as(_ & Final & _ & Ct).
split.
{ pose proof R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Room & Top & _).
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart)by
(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n heap_limit)with scratchStart in Lim;lia).
unfold gas_cell in Target|-*;now rewrite(recovery_low _ _ _ Fr Change _ Below),Target,(recovery_low _ _ _ Fr Fee _ Below). }
split.
- destruct(recovery_sandwich s h u t child Fee High Change)as(H & K0).
split;[intros a A;apply H;[pose proof(proj1 Fr);lia|apply recovery_away;auto]|].
intros k I;apply K0;cbn in I|-*;tauto.
- split.
+ intros O Q;exact(proj1(recovery_held u t child bs tx msg fence first O Fr Change
(Move O(proj1(recovery_held s h child bs tx msg fence first O Fr Fee Q))))).
+ split.
* intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
* split;[|exact(Ct Child)].
unfold gas_cell;rewrite(f_equal memory End:memory t=memory last);unfold gas_cell in Flag.
rewrite Flag;intro Eq;injection Eq as E;exact(NZ E).
Qed.
End Qz2ff5.

Module Qz2ff6.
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
Import Qz2342 Qz2011 Qzd4 Qz1e6f Qz167d Qz4a Qzde Qze98 Qz1828 Qz5 Qzc08 Qz159.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma recovery_seed (x y:T) child bs pl rows n bo arr tx log address builder msg fence first floor:
frame_record child ->recovery_change x y child ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
rollback_live y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first /\
forall b len,journal_separated x tx log b len ->journal_separated y tx log b len.
Proof.
intros Fr C (Before & After & Bo & Arr & _) Live.
pose proof C as(G & D & B & _).
pose proof Live as(rn & _ & _ & N & Cap & _ & _ & (h & _ & _ & _ & H & Al & Max & _ & TL & MF & Fst & Limit & _) & _).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply(recovery_low _ _ _ Fr C);change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(rollback_live_heap x y h h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first
Live _ ltac:(now rewrite G) ltac:(now rewrite G) ltac:(now rewrite G) Before ltac:(lia)).
constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- intros b len Sep count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as <-.
unfold heap_ptr_at in Hp;rewrite G,H in Hp;injection Hp as <-.
rewrite(journal_cell_keep x y log tx h i 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame y x h h _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl (eq_sym D)(eq_sym B)).
intros c k a Seg(Lo & Hi);symmetry;apply Keep;pose proof(ready_segments_below y h r c k Ready Seg);lia.
+ intros(off & Io & S);apply NotTx;exists off;split;[exact Io|].
unfold gas_cell in S|-*;rewrite Keep;[exact S|].
rewrite frame_slot_offset by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End Qz2ff6.

Module Qz2ff7.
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
Import Qz21bc Qz2011 Qz8b7 Qzf0c Qzd4 Qz1 Qz1e6f Qz467 Qz325 Qz167d Qzf2 Qzde Qz3d1 Qz1ba Qz18 Qz1b6b Qz54 Qz2ff1 Qz2fdf Qz2ff4 Qz1981 Qz1377 Qz11fb Qz5 Qz670 Qz1010 Qz22e7 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_creation_sites {F}(en z:state 64 F) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach Qz325.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid rec 8=panSem.Word prev ->
(gas_cell en child 160=panSem.Word(n2w 0) ->
gas_cell mid msg 32=gas_cell en msg 32 /\
(deposit_high en mid child /\
preserves_regions en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory mid a=memory en a)) /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->child_message_links mid child msg) /\
(gas_cell mid child 160=panSem.Word(n2w 0) ->caller_table_links mid)) /\
(gas_cell en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,state_frame e=state_frame en ->witer journal_guard journal_body e last ->
state_frame mid=state_frame last ->has_word e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->journal_separated en tx log b len)).

Lemma creation_sites_account (en z:S) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped en ->frame_record child ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
child_message_links en child msg ->reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->
pop_creation_sites en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
pop_account_sites en z child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fc Links Bounds Ch Res Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean & Fail).
destruct(classical_dec(gas_cell en child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact(Clean Z)|].
destruct(failed_deposit_replay en sn mid child bs pl rows n bo arr tx log buf msg fence first floor
((parent,prev)::rest) M Fc Links Bounds Ch Res Eq K C NZ Pre (Fail NZ))
as(Target & (High & Keys & _) & Move & Child & Park).
split;[exact Target|].
split.
- split.
+ split.
* intros a A;apply High;change(w2n heap_limit)with scratchStart;pose proof(proj1 Fc);lia.
* intros k I;apply Keys;cbn in I|-*;tauto.
+ split;[intros O R;exists O;split;[exact(Move O R)|intros;assumption]|exact Park].
- split;[intros _;exact Child|].
intro Z;exfalso;apply NZ;rewrite <-Z;unfold gas_cell;symmetry;apply High.
change(w2n heap_limit)with scratchStart;rewrite frame_offset by(first[exact Fc|lia]);pose proof(proj1 Fc);lia.
Qed.
End Qz2ff7.

Module Qz2ff8.
Import Qz234c.
Import Qz2fd8.
Import Qz2fdc Qz8f2.
Import SourceSemantics Parameters.
Import Qz2fe1 Qz1e Qz44f Qze97.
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
Import Qz2342 Qz2543 Qz2544 Qz2341 Qz2011 Qz8b7 Qzf0c Qzd4 Qz3 Qz1 Qz1e83 Qz1e6f Qz499 Qz467 Qz325 Qz167d Qzf2 Qzde Qz3d1 Qz1ba Qz18 Qz81 Qz54 Qz2ff1 Qz2ff5 Qz2fe0 Qz2ff6 Qz2ff7 Qz1981 Qz1377 Qz11fb Qz5 Qz1010 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_publication_sites {F}(en z:state 64 F) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach Qz325.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid rec 8=panSem.Word prev ->
(gas_cell en child 160=panSem.Word(n2w 0) ->

(forall d done err h last,
reached Qz325.finish_body en (function_body guestFn_create_finish)d ->
has_word d(strlit "child")child ->has_word d(strlit "msg")message ->state_frame d=state_frame en ->
evaluate(function_body guestFn_create_finish,d)=(Some(Exception(strlit "EvmErr")(ValWord err)),done) ->
reached Qz325.finish_body en create_exception_handler h ->
state_frame h=state_frame done ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame mid=state_frame last ->
forall u,evaluate(failed_create_restore,h)=(None,u) ->evaluate(recovery_suffix,u)=(None,last) ->
forall e w snap count,state_frame e=state_frame h ->witer journal_guard journal_body e w ->
state_frame u=state_frame w ->has_word e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->journal_separated en tx log b len)) /\
(gas_cell en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,state_frame e=state_frame en ->witer journal_guard journal_body e last ->
state_frame mid=state_frame last ->has_word e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->journal_separated en tx log b len)).

Lemma publication_sites_account (start en z:S) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
reached Qz1e.entry_call start Qz325.finish_body en ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
runtime_message_tables en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
publication_getters start (clock z) ->publication_clears start ->w2n(block_key_address bs)+59<=w2n tx ->
creation_journal_names en log ->mapped en ->frame_record child ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
child_message_links en child msg ->reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->
payment_saved_key bs tx msg fence first en child rec ->
pop_publication_sites en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
pop_account_sites en z child rec parent prev rest bs tx msg fence first.
Proof.
intros Ms Base Low HitEn Cursor Rt Get Clear Gap Names M Fc Links Bounds Ch Res Keys Sites.
refine(creation_sites_account en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Fc Links Bounds Ch Res _).
intros result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean & Fail).
split;[|exact Fail].
intro Zero;pose proof(Clean Zero)as Seed.
assert(Z:gas_cell sn child 160=panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(deposit_frames Qz325.finish_body en sn mid child message (lreach_reached _ _ _ _ Path)
(proj1 M) K C Msg Z Pre)as(d & done & At & Kid & Name & Frame & Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv & Body & End)|(err & h & last & Body & Hit & Err & Caught & Handler & End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
destruct(published_regions en mid child message bs tx msg fence first ((parent,prev)::rest)
M (proj1 Chain) Fc Res Links Ret (writers_publish start en mid z _ child message bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _
Ms Base Low HitEn Run Get Clear Gap Names (ex_intro _ floor Bounds) Fc Cursor Rt Res (Keys (proj1(proj2(proj2 Link))) message (proj2(proj2(proj2 Link))))))as(Target & H & Pass & Park & Flag & L).
split;[exact Target|].
exact(conj(conj H(conj Pass Park))(conj(fun NZ=>False_rect _ (NZ Flag))(fun _=>L))).
- pose proof(Seed d done err h last At Kid Name F Body Hit Caught Err Handler End)as Dirty.
destruct(caught_before_restore en d done h child err M (proj1 Chain) F Body Caught)as(_ & Fee).
assert(Keep:forall u,evaluate(failed_create_restore,h)=(None,u) ->evaluate(recovery_suffix,u)=(None,last) ->
forall e w snap count,state_frame e=state_frame h ->witer journal_guard journal_body e w ->
state_frame u=state_frame w ->has_word e(strlit "snap")snap ->
FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live h bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->journal_separated h tx log b len).
{ intros u Restore Tail e w snap count E W U S0 N Lt.
rewrite(proj1 Fee)in N.
destruct(Dirty u Restore Tail e w snap count E W U S0 N Lt)as((address & Live) & Sep).
destruct(recovery_seed en h child bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first floor
Fc Fee Bounds Live)as(L & Move).
split;[now exists address|intros p r I b len Part;exact(Move b len(Sep p r I b len Part))]. }
destruct(caught_deposit_regions en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor
((parent,prev)::rest) M Fc (proj1 Chain) Empty Links Bounds Ch Res F Body Caught Err Handler End Keep)
as(Target & H & Pass & Park & NZ & Child).
split;[exact Target|].
split;[split;[exact H|split;[intros O R;exists O;split;[exact(Pass O R)|intros;assumption]|exact Park]]|].
exact(conj(fun _=>Child)(fun E=>False_rect _ (NZ E))).
Qed.
End Qz2ff8.

Module Qz2ff9.
Import Qz2f71 Qz2f75 Qz24b3 Qz1f4d.
Import Qz2fd8.
Import Qz2fdc.
Import Qz2f73 Qz1010 Qz467 Qz1ea2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206a Qz1f4d Qzd4 Qz46d Qz1893 Qz325 Qzf4a Qz1af Qz1b9 Qz1b3 Qz1b4 Qzde Qz1376 Qz3d1 Qz8b1 Qz378 Qz189a Qz473 Qz3b8 Qzf46 Qzf Qz1da Qz2e5 Qz1b67 Qz5d5 Qze93 Qz81 Qz54 Qz2489 Qz248c Qz2fe5 Qz2fc2 Qz2fc4 Qz2488 Qze3 Qz5 Qz1e Qz1349 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition timed_exit_support {F}(start x y:state 64 F):=
forall child rec parent prev,
active_child x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->gas_cell x rec 8=panSem.Word prev ->frame_record child ->
forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz325.finish_body en ->
reached frame_iteration(dec_clock x)Qz325.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz325.finish_body,en)=(r,z) ->finish_or_error r ->clock y<=clock z ->
active_child en child ->reached Qz1e.entry_call start Qz325.finish_body en /\message_support en child parent /\
forall sn post,lreach Qz325.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,post) ->rollback_ready post child.


Lemma timed_support input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1e.entry_call start(cut+1) ->
saved_pair_words Qz1e.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->timed_exit_support start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached Qz1e.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(reached_trans _ _ _ _ _ _ Iter Visit)as Hit.

assert(Late:cut+1+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
destruct(timed_entry_transport input ctxt s0 k (cut+1) head x ep en D Layout Late H Pre On Iter Route Edge)as(_ & Keys).
destruct Bx as(kid & rec & tail & root & stack & Ex & Rest).
destruct Ex as(_ & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & SW)).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec1))in Cur1.
rewrite Cur in Cur1;injection Cur1 as <-.
unfold active_child in Act1,Act;rewrite Act in Act1;injection Act1 as <-.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur).
split;[exact Hit|].
split.
2:{ exact(timed_ready_creation input ctxt s0 k (cut+1) en z result c D r Layout CurEn Rlo ltac:(lia) U P Hit Body
(N.le_trans _ _ _ Low Time) Active Fc). }
pose proof(evaluate_clock _ _ _ _ Body)as Bound.
split;[exact(timed_ready_fin input ctxt s0 k (cut+1) en c D Layout ltac:(lia) Hit Active Fc)|].
exact(proj1(Callbacks c r p pr Act Cur Slot Previous mid ep en result z At Mid Sel Call Route Edge Hit End Body Flow (N.le_trans _ _ _ Low Time))). }
Qed.
End Qz2ff9.

Module Qz2ffa.
Import Qz24b3 Qz2ff9.
Import Qz2fd8.
Import Qz2fdc.
Import Qz2f73 Qz1010 Qz467 Qz1ea2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206a Qz1f4d Qzd4 Qz46d Qz1893 Qz325 Qzf4a Qz1af Qz1b9 Qz1b3 Qz1b4 Qzde Qz1376 Qz3d1 Qz8b1 Qz378 Qz189a Qz473 Qz3b8 Qzf46 Qzf Qz1da Qz2e5 Qz1b67 Qz5d5 Qze93 Qz81 Qz54 Qz2489 Qz248c Qz2fe5 Qz2fc2 Qz2fc4 Qz2488 Qze3 Qz5 Qz1e Qz1349 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition cleanup_packet_sites {F}(start x y:state 64 F) bs tx msg fence first:=
forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
full_packet x parent prev ->gas_cell y msg 32=gas_cell x msg 32 /\pop_paths x y child parent prev rest bs tx msg fence first.

Definition receipt_saved_output {F}(x:state 64 F):=
forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->holds(suspended_output parent rec)(memory x).

Definition receipt_exit_support {F}(start x y:state 64 F):=
forall child rec parent prev,
active_child x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->gas_cell x rec 8=panSem.Word prev ->frame_record child ->
forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz325.finish_body en ->
reached frame_iteration(dec_clock x)Qz325.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz325.finish_body,en)=(r,z) ->finish_or_error r ->clock y<=clock z ->
active_child en child ->reached Qz1e.entry_call start Qz325.finish_body en /\message_support en child parent /\
forall sn post,lreach Qz325.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,post) ->rollback_ready post child.

Definition cleanup_packet_rule (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first:=
forall x y j,Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(publication_getters start (clock y) ->publication_clears start ->receipt_saved_output x ->receipt_exit_support start x y ->cleanup_packet_sites start x y bs tx msg fence first) ->
gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.

Lemma cleanup_packet_at input ctxt s0 k cut head bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1e.entry_call start(cut+1) ->
saved_pair_words Qz1e.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1e.entry_call start driver head ->
(forall x,Qzf46.driver_prefix head x ->cut+1<=clock x ->guest_arenas x) ->
cleanup_packet_rule start head (cut+1) bs tx msg fence first.
Proof.
intros D start Layout U P Res H Arena x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
refine(receipt_pop_resume input ctxt s0 k cut head bs tx msg fence first x y j
D Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order _).
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev (or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
pose proof(timed_support input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites (getters_from_start input ctxt s0 k (cut+1) (clock y) D U P Low) (clears_from_start input ctxt s0 k D) Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target & Paths).
split;[exact Target|]. destruct Paths as[(Span & Pass)|
(u & z & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & Prefix & Suffix & Pass & End)].
- exact(pop_without_merge x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(pop_with_merge x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
Qed.
End Qz2ffa.

Module Qz2ffb.
Import Qz2fc7.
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
Import Qz182f Qz29cb Qz1b10 Qz1b08 Qzde Qz1376 Qz3d1 Qz1323 Qz248c Qz2fc6 Qz2fc4 Qz1377 Qz5 Qz670 Qz134c Qz159.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma catch_pop_span (x u z y:T) parent prev rest hp:
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
full_packet u parent prev ->heap_ptr_at u hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment x p b len ->w2n b+len<=scratchStart) ->
pop_span x u z parent rest ->pop_tail z y parent prev ->
pop_span x u y parent rest.
Proof.
intros Fr Low Gap Full Ptr Limit Fit (D & G & W & Park)(E & Grow & Heap & _).
refine(conj(eq_trans E D)(conj(fun low A=>Grow low(G low A))(conj _ _))).
- intros q Q;refine(eq_trans _ (W q Q)).
destruct(active_cell_shape_hp u parent prev hp q (full_pair u parent prev Full) Fr Ptr Q)as[H|H].
+ apply Heap;left;lia.
+ apply Heap;now right.
- intros p r Old b len Part q Cell;refine(eq_trans _ (Park p r Old b len Part q Cell)).
apply Heap;left;specialize(Fit p r Old b len Part);unfold contained_word in Cell;lia.
Qed.

Theorem catch_pop_paths (x z y:T) child rec parent prev rest bs tx msg fence first:
current_chain x child rec ((parent,prev)::rest) ->
packet_owner x bs tx msg fence first ->
frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
full_packet x parent prev ->pop_tail z y parent prev ->
pop_paths x z child parent prev rest bs tx msg fence first ->
pop_paths x y child parent prev rest bs tx msg fence first.
Proof.
intros C (owns & R & Seg) Fr Gap Low Room Before Effect Paths.
destruct R as(hp & _ & _ & _ & Ptr & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
change(w2n hp<=scratchStart)in Limit.
assert(Fit:forall p r,List.In(p,r)rest ->forall b len,relocated_segment x p b len ->w2n b+len<=scratchStart).
{ intros p r Old b len Part.
destruct(Bound b len (Seg child rec _ C p r (or_intror(or_intror Old)) b len (or_introl Part)))as(_ & _ & Roof);lia. }
pose proof Effect as(_ & _ & _ & Pass).
destruct Paths as[(Span & Move)|(u & v & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & First & Last & Move & End)].
- left;split;[exact(catch_pop_span x x z y parent prev rest hp Fr Low Room Before Ptr Limit Fit Span Effect)|].
intros old Rt;destruct(Move old Rt)as(more & Ru & Sub).
exists more;exact(conj(Pass bs tx msg fence first more Ru) Sub).
- right;exists u,v,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj First(conj _(conj Move
(preserve_reservations_trans v z y _ _ _ _ _ End (Pass bs tx msg fence first))))))))).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(H & Al & Lim & _).
destruct(success_heap_growth u v h M H Al Lim Call)as(k & P & _ & _ & Hi).
destruct First as(D & G & W & _).
pose proof(full_packet_frame x u parent prev Before D G W)as Full.
pose proof(returned_collection_full u v parent prev h child M Fr Gap (proj1(proj1 I)) Ch H Lim Al Full Call)as Returned.
exact(catch_pop_span x v z y parent prev rest k Fr Low Room Returned P Hi Fit Last Effect).
Qed.
End Qz2ffb.

Module Qz2ffc.
Import Qz248e Qz167f.
Import Qz234c Qz229a Qz4a.
Import Qz2fd8.
Import Qz2fdc.
Import Qz44f.
Import Qz2ff8.
Import Qz2fdf Qz26ec.
Import Qz2fe7 Qz133c Qz8f2 Qzd65.
Import Qz2fcd Qz2488.
Import Qz1959 Qz86b Qz2fc5 Qz71b Qz29c6 Qz29c7 Qz4f Qz1b6b Qz3b9 Qz184b.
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
Import Qz1b6d Qz27f8 Qz2011 Qz292b Qz1f4d Qz8b7 Qzd4 Qz46c Qz2045 Qz46d Qz1e6f Qz1893 Qz1899 Qz325 Qzf4a Qz167d Qz1af Qz2e2 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1376 Qz3d1 Qz8b1 Qz473 Qz1ba Qz3b8 Qzf Qz18 Qz1374 Qz2e5 Qz2ac Qz1b67 Qze93 Qz81 Qz54 Qz248c Qz2ff1 Qz2fc6 Qz2ff3 Qz2fe5 Qz2ff0 Qz2ffa Qz2ffb Qz2fc7 Qz1377 Qz5 Qz3b9 Qz1375 Qz22e7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition cleanup_exit_sites {F}(x y:state 64 F) bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
full_packet x parent prev ->
forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->
parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first.

Theorem cleanup_from_exit (start x y:T) j bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
creation_journal_names x log ->mapped x ->banked_buffer_head start x ->packet_full_head start x ->
packet_owner x bs tx msg fence first ->receipt_packet_stack x msg ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x ->
w2n(block_key_address bs)+59<=w2n tx ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
payment_key_stack bs tx msg fence first x ->
cleanup_exit_sites x y bs pl rows n bo arr tx log buf msg fence first ->
publication_getters start (clock y) ->publication_clears start ->receipt_saved_output x ->receipt_exit_support start x y ->cleanup_packet_sites start x y bs tx msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Run Next Step Keys Sites Get Clear Saved Support
child rec parent prev rest Chain Fr Gap St Obs Before.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:driver_active y)by(destruct(frame_loop_enter y Next)as(w & G & Pos & _);exists w;split;assumption).
destruct(continuing_epilogue_trace_timed(dec_clock x)y j(proj1 M)Run Act Step)
as(mid & ep & en & At & Mid & Sel & Call & Route & Edge & Visit & End & Raw).
assert(Actual:exists result z,evaluate(Qz325.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z /\
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u)).
{ destruct Raw as[(rv & z & E0 & Eq & Time)|(exn & z & E0 & (h & u & _ & H & _ & Catch & U) & Time)].
- exists (panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists (Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result & z & BodyRun & Flow & Time & Exit).
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(nested_frame_geometry _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(nested_frame_geometry _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _ (dec_clock x) _ _ M Visit).
assert(Older:forall p r,List.In(p,r)rest ->frame_record p).
{ intros p r Old;exact(proj2(nested_records_above _ _ _ _ _ N p r (or_intror Old))). }
destruct(pop_epilogue_call start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia) Older Links Geo Mid Call End (fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn & LinksEn & Move & ChildEn & High & Transfer).
destruct Warm as(ev0 & rec0 & wa & wb & _ & _ & _ & (Ev0 & _) & Rt & _ & Child0).
unfold active_child in Ev0;rewrite A in Ev0;injection Ev0 as <-.
pose proof(Move (message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) Rt)as RtEn.
assert(Resources:pop_resources en parent prev rest bs tx msg fence first).
{ refine(parked_resources x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets. }
assert(RootEn:pop_roots en bs tx msg fence first).
{ exists(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(full_packet_frame x en parent prev Before D0 G0 W0)as Packet.
pose proof(child_has_parked_bank start x child rec parent prev rest (proj1 Full) Chain)as Bk.
pose proof(proj2(proj1(suspended_bank_exact x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->gas_cell en parent i=gas_cell x parent i).
{ intros i I;apply(proj1 High);change(w2n heap_limit)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:parent_push_fits en parent).
{ unfold parent_push_fits,cell_nat in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:return_log en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(log_slots x en parent prev _ (ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(epilogue_chain start x en child rec _ Bank Chain (executing_stack_floor _ _ _ Ex) High))as Ce.
destruct(proj1 Ex)as(_ & _ & (empty & Empty) & _).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h & u & H & Catch & U)].
- rewrite <-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(Su:startup_stack u parent prev)by(change(startup_stack(state_frame u)parent prev);now rewrite <-U).
rewrite <-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(catch_observed h u parent prev Mh Fr Room Su Catch))). }
assert(Parent:memory x rec=panSem.Word parent /\gas_cell x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail & E0);injection E0 as <- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent & Previous).
pose proof(proj1(proj1(nested_frame_geometry _ _ _ N)))as Fc.
assert(Finish:finish_or_error(Some result))by(destruct Flow as[(rv & ->)|(exn & ->)];[exact Logic.I|reflexivity]).
assert(GetZ:publication_getters start (clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 (N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en (Some result) z At Mid Sel Call Route Edge Visit End BodyRun Finish Time (proj1 Ce))as(HitEn & Fields & Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_ & _ & _ & b & q & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & _ & _ & _ & Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_ & (hp & _ & _ & _ & Ptr & _ & Limit & _) & _).
pose proof(parked_output_state start x en child rec parent prev rest hp Bank Chain (Saved parent rec B Parent) Fr ltac:(lia) Ptr Limit High)as Parked.
pose proof(output_at_entry start x en child rec parent prev rest Bank Chain
(Saved parent rec B Parent)(executing_stack_floor _ _ _ Ex) Fr High)as Output.
assert(EntryKey:payment_saved_key bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(executing_stack_floor _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(nested_frame_geometry _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->gas_cell en rec i=gas_cell x rec i).
{ intros i Small;unfold gas_cell;apply(proj1 High);change(w2n heap_limit)with scratchStart.
destruct Fc as(_ & Roof & _);rewrite frame_slot_offset by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec (or_introl eq_refl) Tag pm Field)as(key & Cell & AboveKey & Held).
exists key;split;[|exact(conj AboveKey(created_key_keep x en bs tx msg fence first key Move Held))].
unfold gas_cell;rewrite(proj1 High);[exact Cell|change(w2n heap_limit)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->
parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(parked_journal_end x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ _ Links Geo Mid Call End _).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
destruct(epilogue_exit mid ep (proj1 Mm) Call)as[Same|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
+ rewrite(f_equal globals (eq_trans End (eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+ destruct(pop_restore_started e last W)as[->|(snap & cnt & _ & Name0 & Lt)].
* assert(Eq0:state_frame en=state_frame x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
* rewrite(f_equal globals (eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:pop_publication_sites en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
destruct(pop_account_path en z child rec parent prev rest bs tx msg fence first result empty Me Ce WordEn Fr ltac:(lia)
Room Flow BodyRun Out Fc ltac:(lia) Parked Fields Fit Log Packet Resources RootEn
(ChildEn Fc Child0) (fun u=>switched_handles en u parent prev bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
msg fence first RtEn LinksEn Addr)
(deposit_entry_packets x en root stack child rec parent prev rest bs tx msg fence first N
ltac:(destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets) High Transfer)
ltac:(intros post Pass L u Sw;
destruct(Pass (message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) RtEn)
as(more & Ru & Sub);
exact(switched_handles post u parent prev bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset post bs tx msg fence first _ more Ru Sub) L Addr Sw))
Restore Output
(publication_sites_account start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Ms Base Low HitEn Cursor RtEn GetZ Clear Addr
(creation_journal_reached frame_iteration (dec_clock x) _ en log (proj1 M) ltac:(split;reflexivity) Visit Jx)
Me Fc LinksEn Geo (ChildEn Fc Child0) (proj1 Resources) EntryKey Paths))as(v & (TargetV & Short) & Tail).
assert(Total:pop_tail v y parent prev).
{ refine(pop_tail_join v z y parent prev Tail _).
refine(catch_tail z y parent prev Fr ltac:(lia) Room _).
exact(pop_suffix_effect z y parent prev Mz Fr ltac:(lia) Room St Exit). }
split.
{ rewrite <-TargetEn,<-TargetV;unfold gas_cell;apply(proj1(proj2(proj2 Total)));left.
pose proof RtEn as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
refine(catch_pop_paths x v y child rec parent prev rest bs tx msg fence first Chain Own Fr Gap ltac:(lia) Room Before
Total (transfer_pop_paths x en v child parent prev rest bs tx msg fence first Transfer Short)).
Qed.
End Qz2ffc.

Module Qz2ffd.
Import Qz2a0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qz188e Qz21bc Qz2472 Qz2a3d Qz21b0 Qz28ca Qz182f Qz28e6 Qz1f4d Qzd4 Qz1893 Qz188f Qz1a9 Qz1b3 Qz1b0 Qz1376 Qz3d1 Qz8b1 Qz1be7 Qz1bef Qz2ef3 Qz18 Qz1374 Qz46f Qz136c Qz1b67 Qz2489 Qz1be6 Qz1377 Qz5 Qz670 Qz3b9 Qz3ca Qz63.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Preserve relocated segments of the older frames and recover the child
   packet only if the active frame changes. *)
Definition launch_packet_sites {F}(s t:state 64 F) ev rec tail:=
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) /\
(exists l,bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l).

Lemma launch_receipt_order (s:S) frames:packet_order s frames ->packets_ordered s frames.
Proof.
induction frames as[|[p r] rest IH];[exact(fun _=>Logic.I)|].
intros(_ & O & Sep);exact(conj(IH O)Sep).
Qed.

Theorem launch_packet_head (start x u:S) lower root stack ev rec tail pc bs tx msg fence first:
let a:=frame_call_state(before_selection(dec_clock x))pc in
let y:=leave_dispatch(dec_clock x)u pc in
mapped x ->guest_arenas x ->evaluate(frame_dispatch_call,a)=(None,u) ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_full_head start x bs tx msg fence first ->
preserves_regions a u bs tx msg fence first ->
(qbb a ev rec u \/child_publication start a a u ev rec tail lower) ->
banked_buffer_head start y ->receipt_order y ->
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
(~active_child u ev ->~packet_loss_shape u) ->
launch_packet_sites x y ev rec tail ->
packet_full_head start y.
Proof.
intros a y M (hp & fp & sp & (Hp & _) & _) Call C N ((Bank & X) & Res) Pass Route Next Ord Hot Empty (Heap & Parent).
destruct(X ev rec tail C)as((l & Inv) & Park).
assert(Obs:observed_equal x y ev rec)by(destruct Route as[((St & H) & _)|(H & _)];exact H).
pose proof(transport_spill_links x y ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(Move:preserves_regions x y bs tx msg fence first).
{ intros owns R.
destruct(Pass owns (preserve_reservations_frame x a bs tx msg fence first eq_refl owns R))as(more & T & Sub).
exists more;exact(conj(preserve_reservations_frame u y bs tx msg fence first eq_refl more T) Sub). }
destruct(launch_family x y root stack ev rec tail l bs tx msg fence first hp
(proj1(evaluate_invariants _ _ _ _ Call)) (dispatch_allocated a u M Call) N Hp Inv
(Res ev rec tail C) Move Heap Park Obs Hot)as((Fp & Tl & Sep) & Away & Held).
pose proof(banked_buffer_launch _ _ Next)as B.
destruct Route as[((((Et & Ct & _) & _) & _) & _) | (_ & _ & Capture & child & fresh & kind & m & Et & Ct & _ & _ & Below & NZ & Link & _)].
- destruct Parent as(lp & Place & Slot).
exact(proj1(reserved_pushed_head start y ev rec tail lp bs tx msg fence first B
(conj Et(conj Ct Sp)) Held Fp Tl Sep Place Slot Away)).
- assert(Diff:~active_child u ev).
{ unfold active_child in Et|-*;intro E;rewrite Et in E;injection E as <-.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia. }
destruct(Capture Diff fresh Ct)as(_ & _ & Ready).
destruct(published_child_packet y child fresh (mapped_preserved _ _ _ _ Call M)
(ready_operand_data u y child fresh eq_refl (Ready child Et)))as(Full & lc & Place & Slot).
pose proof(spill_child y child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:current_chain y child fresh ((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(tail_full_push y ev rec tail Fp Tl)as All.
refine(proj1(reserved_pushed_head start y child fresh _ lc bs tx msg fence first B Ct0 _ Full All
(ordered_active_sep y child fresh _ (launch_receipt_order y _ (Ord _ _ _ Ct0)) Full All) Place Slot
(conj Parent(conj Sep Away)))).
destruct Held as(owns & T & Kept);exists owns;split;[exact T|].
intros p r [Pair|I] b len Rel.
+ injection Pair as <- <-;exfalso;apply(Empty Diff);exists child;split;[exact Et|left;exists b,len;now left].
+ exact(Kept p r I b len Rel).
Qed.

Lemma publication_fresh (start a u:S) ev rec tail lower:
mapped u ->(qbb a ev rec u \/child_publication start a a u ev rec tail lower) ->
~active_child u ev ->~packet_loss_shape u.
Proof.
intros M [(((Act & _) & _) & _)|(_ & _ & Capture & child & fresh & kind & msg & Act & Cur & _)] Diff.
- exfalso;exact(Diff(proj1 Act)).
- destruct(Capture Diff fresh Cur)as(_ & _ & Ready).
destruct(Ready child Act)as(_ & _ & Seed).
exact(proj2(Seed u M eq_refl)).
Qed.
End Qz2ffd.

Module Qz2ffe.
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
Import Qz27e2 Qz28e7 Qzd4 Qz3 Qz1 Qz2ee Qz1899 Qz189f Qz1a9 Qz4a Qz2c2 Qzde Qz1376 Qz3d1 Qz8b1 Qz480 Qz18 Qz2c Qz136c Qz188c Qz10 Qz1894 Qz81 Qz54 Qz2ffd Qz248c Qz474 Qz1377 Qz165f Qz5 Qz1c5c Qzc Qze63 Qz159 Qz4f Qz68.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition launch_handler_fields {F}(a z:state 64 F) ev rec tail:=
launch_packet_sites a z ev rec tail /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory z p=memory a p).

Definition launch_handler_sites {F} op main (start a:state 64 F) ev rec tail:=
(forall h y r,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return r),y) ->
launch_handler_fields a y ev rec tail) /\
(forall h y exn,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
active_child y ev /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word y /\launch_handler_fields a y ev rec tail).

Theorem launch_handler_dispatch op main(start a out:S) ev rec tail hp:
packet_state a ev rec tail ->heap_ptr_at a hp ->scratchStart<=w2n rec ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment a p b len ->
w2n b+len<=scratchStart) ->
List.In op [240;241;242;244;245;250] ->
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
launch_handler_sites op main start a ev rec tail ->
evaluate(frame_dispatch_call,a)=(None,out) ->launch_handler_fields a out ev rec tail.
Proof.
intros Pack Hp Low Bounds Kind Site Fetch M Fe Gap (Success & Failed) Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:activation_opcode op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(opcode_installed op Valid))as Fn.
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(handler_return_gen main start en z op _ _ rv (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(launch_handler_fields a (state_frame z) ev rec tail).
rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(handler_exception_gen main start en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:active_child (state_frame z) ev /\
FLOOKUP(globals(state_frame z))(strlit "cur_cont")=Some(ValWord rec) /\
empty_word(state_frame z) /\launch_handler_fields a (state_frame z) ev rec tail).
{ rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Ez & Cz & Bz & (Heap & l & Pl & Slot) & Keep).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(launch_handler_fields a (state_frame out) ev rec tail).
rewrite End;split.
+ split.
* intros p r I b len D q Inside.
change(memory u q=memory a q);rewrite <-(Heap p r I b len D q Inside).
apply Words;destruct Inside as(_ & Inside);specialize(Bounds p r I b len D).
pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
split.
-- intros i OffsetIn Alias;subst q;cbn[List.In]in OffsetIn;rewrite frame_slot_offset in Inside by(change(dimword 64)with 18446744073709551616;intuition lia);lia.
-- intro Alias;subst q;rewrite frame_slot_offset in Inside by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(packet_placement u ev rec).
assert(Same:forall i,List.In i [8;88;232] ->gas_cell u ev i=gas_cell z ev i).
{ intros i I;unfold gas_cell;apply Words;split.
- intros off Off SameAddr;apply offset_equal in SameAddr;change(dimword 64)with 18446744073709551616 in *;
cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap).
+ intros p Own High;rewrite <-(Keep p Own High);apply Words.
exact(cell_handler_outside a ev rec hp p (full_pair a ev rec (proj1 Pack)) Fe Hp Low Own).
Qed.

Lemma owned_launch_fields op main (start a u:S) ev rec tail l bs tx msg fence first:
current_chain a ev rec tail ->xinv ev rec tail l a ->packet_owner a bs tx msg fence first ->
List.In op [240;241;242;244;245;250] ->
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
launch_handler_sites op main start a ev rec tail ->
evaluate(frame_dispatch_call,a)=(None,u) ->launch_handler_fields a u ev rec tail.
Proof.
intros C (Exec & Pack & _) (owns & R & Seg) Kind Site Fetch Ma Fr Gap Fields Call.
destruct R as(hp & _ & _ & _ & H & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
refine(launch_handler_dispatch op main start a u ev rec tail hp Pack H (executing_stack_floor a ev rec Exec)
_ Kind Site Fetch Ma Fr Gap Fields Call).
intros p r I b len D;change(w2n heap_limit)with scratchStart in Limit.
exact(N.le_trans _ _ _ (proj2(proj2(Bound b len(Seg ev rec tail C p r I b len(or_introl D))))) Limit).
Qed.
End Qz2ffe.

Module Qz2fff.
Import Qz2f26 Qz2f22 Qz71b Qz250a Qz2f25 Qz28f7 Qz1197.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qzf0c Qz3 Qz2e96 Qz188a Qz1a9 Qzde Qz2c8 Qz480 Qz127b Qz23 Qz2e97 Qz206d Qz24f3 Qz1bee Qz18 Qz872 Qz2ac Qz5d5 Qz31e Qz81 Qz479 Qz54 Qz55 Qz2ffe Qz1cc Qze3 Qze97 Qz5 Qz1e Qz12c1 Qz2072 Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition quiet_packet_fields {F} op (a:state 64 F) ev rec tail:=
forall h y result,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(result,y) ->
( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->
launch_handler_fields a y ev rec tail.

Lemma quiet_packet_handler tail input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
((forall e pre,reached frame_dispatch_call a(function_body(opcode_decl op))e ->state_frame e=state_frame a ->
evaluate(started_prefix(function_body(opcode_decl op)),e)=(None,pre) ->parent_push_fits pre ev) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
preserves_invocation(started_prefix(function_body(opcode_decl op)))h(rjbL h ev rec)site name args) ->
quiet_packet_fields op a ev rec tail) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Finish.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached Qz1e.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(early_handler_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(warm_inv_anch input ctxt s0 k lower a u e e ev rec started_mark(function_body f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(early_handler_warm a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached Qz1e.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(early_handler_room input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0 (Ix0 & Fits0) En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(warm_inv_fits _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0
(conj(proj1 Ix0)(proj1(proj2 Ix0))) En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(early_handler_warm a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
assert(Fields:quiet_packet_fields op a ev rec tail).
{ apply Finish.
2:{ intros h At Eq.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
exact(WWcb h _ Kind At (reached_trans _ _ _ _ _ _ Site At) Eq). }
intros e pre Rl Feq Pre.
set(f0:=opcode_decl op)in *.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(WRcb e f0 Kind Rl Root Feq)as Rooms.
assert(Ie:rjbL e ev rec e).
{ assert(MG:memory_globals e=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Feq);
split;[exact(conj(executing_stack_data a e ev rec MG Ex)(fun q _=>eq_refl))|];
split;[exact(buffer_data_transfer a e ev MG Pb)|];
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
refine(proj2(quiet_light_room e ev rec Fr Gap e pre f0 Kind Me _ Ie Pre)).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At (Ix & Fits) Enter InnerBody Fl.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(light_extend start x z e site' ev rec args p ls rt r (proj1 M) Root' Here' Mx Fr Gap Ix Enter InnerBody Fl)|].
exact(fits_extend start x z site' ev rec args p ls rt r (proj1 M) Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix)) Enter InnerBody Fl Fits). }
split.
- intros h y r At Eq Run;exact(Fields h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
assert(MG:memory_globals h=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas h).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
destruct(launch_throw_light start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)
Fr Gap(WWcb h _ Kind At Root Eq)(executing_stack_data a h ev rec MG Ex)
(buffer_data_transfer a h ev MG Pb)Ah Run)as((((V & C & E & _) & _) & _) & _).
exact(conj V(conj C(conj E(Fields h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End Qz2fff.
