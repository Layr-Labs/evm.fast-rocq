From Candidate Require Import ProofBatch0057 ProofBatch0122 ProofBatch0076 ProofBatch0092 ProofBatch0054 ProofBatch0000 ProofBatch0077 ProofBatch0069 ProofBatch0066 ProofBatch0016 ProofBatch0003 ProofBatch0022 ProofBatch0014 ProofBatch0005 ProofBatch0114 ProofBatch0130 ProofBatch0129 ProofBatch0120 ProofBatch0127 ProofBatch0015 ProofBatch0043 ProofBatch0047 ProofBatch0013 ProofBatch0004 ProofBatch0103 ProofBatch0126 ProofBatch0084 ProofBatch0096 ProofBatch0080 ProofBatch0097 ProofBatch0035 ProofBatch0062 ProofBatch0045 ProofBatch0042 ProofBatch0123 ProofBatch0091 ProofBatch0055 ProofBatch0099 ProofBatch0100 ProofBatch0121 ProofBatch0009 ProofBatch0001 ProofBatch0083 ProofBatch0007 ProofBatch0023 ProofBatch0086 ProofBatch0027 ProofBatch0124 ProofBatch0026 ProofBatch0094 ProofBatch0089 ProofBatch0041 ProofBatch0012 ProofBatch0056 ProofBatch0063 ProofBatch0036 ProofBatch0067 ProofBatch0046 ProofBatch0037 ProofBatch0095 ProofBatch0053 ProofBatch0061 ProofBatch0044 ProofBatch0110 ProofBatch0058 ProofBatch0082 ProofBatch0024 ProofBatch0081 ProofBatch0085 ProofBatch0073 ProofBatch0072 ProofBatch0059 ProofBatch0006 ProofBatch0074 ProofBatch0079 ProofBatch0093 ProofBatch0018 ProofBatch0090 ProofBatch0038 ProofBatch0039 ProofBatch0065 ProofBatch0071 ProofBatch0060 ProofBatch0088 ProofBatch0028 ProofBatch0078 ProofBatch0118 ProofBatch0075 ProofBatch0087 ProofBatch0070 ProofBatch0008 ProofBatch0033 ProofBatch0064 ProofBatch0102 ProofBatch0128 ProofBatch0105 ProofBatch0107 ProofBatch0019 ProofBatch0098 ProofBatch0034 ProofBatch0049 ProofBatch0011 ProofBatch0109 ProofBatch0051 ProofBatch0112 ProofBatch0125 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0030 ProofBatch0025 ProofBatch0020 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0068 ProofBatch0104 ProofBatch0106 ProofBatch0101 ProofBatch0119 ProofBatch0116 ProofBatch0117.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE Require Parameters.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.

Module Qae1.
Import QaQ.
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
Import Qm9 Qit QmQ QsA Qas QU Qd5 Qde Qdm QaT Qbf QbF QaE QbA QaR QcQ Qer Qct QJ Qac Qii Qae0 QTe QtJ QoC QmD Qaro QauH Qdw Qhg Qaa QN Qam Qar QG Qaz Qad Qdp Qae.
Import Qr1.
Import Qim.
Import Q6Z QaAs.
Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Lemma history_journal_words a b:
runtime_tables_owning a bs tx msg fence first sel ->
reserved_history_reads bs arr tx msg fence first dir a ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n log+journal_bytes<=w2n arr+128 ->
(forall x,w2n arr+128<=w2n x ->w2n x+8<=w2n tx ->
journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp & parts & records & zones & index & H & Max & Frozen & _ & Span) Key End Words.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd & U);destruct Piece as(Piece & Lo & Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _ (ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
right;split;[lia|left;lia].
Qed.

Definition history_table_sites (s:state 64 HostMemory.HostMemory) lower:=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->Keep a b).

Theorem history_tstore_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
history_table_sites head lower ->
history_mutation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Key (Bl & End & Gap & Arr & Floor) Heads (Fin & Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & _) & _) & _ & _ & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _ & _ & _ & _ & _ & _ & J & Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b (runtime_subset a _ _ _ _ _ sel owns (proj1(proj1(proj1 Live))) Incl) (covered_reserved a bs arr tx msg fence first dir sel (runtime_subset a _ _ _ _ _ sel owns (proj1(proj1(proj1 Live))) Incl) Bound) Key ltac:(lia)).
intros x _ _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Entry Fr Space Tables Bl ltac:(lia) J Cap Mode).
Qed.
End History.
End Qae1.

Module QaHy.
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
Import QkH Qaw QRO Qc1 QRz QT QU Qap Qi5 QcP Qxu Qai QJ Qg2 QaHx Qpa Qaa Qbh QaH QaQ QN QG Qbk QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall X,runtime_tables_owning s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey & BlockKey)].
- assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) L)as(Tx & Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _) RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O bs s t).
{ refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl))) _ _ _ _ Run).
- intros u v E (R & A & Fz);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(preserve_reservations_frame u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A & Fz) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad (R & A & Fz) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key (table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) R O A BsR TxR MsgR P88)
as(Post & Own & Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a (Lo & b & len & R & C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.
End QaHy.

Module QaQ4.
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
Import QiY QaVA QaBD Qh3 Qdm Qap QaT Qaq Q33 QKU Qak Qi5 Qlo QNH QQ QcP QbO Qab Qaf7 Qagr QawH Qai QJ Qag QaHy Q7Y QadO Qaa QaQ QN Qam QpO QaFY QG Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_selfbalance_cell input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
w2n sponge_frontier<=w2n bs ->
forall owns,runtime_tables_owning a bs tx msg fence first owns ->
forall addr,w2n bs<=w2n addr ->w2n addr+8<=scratchStart ->
(exists p len,owns p len /\contained_word p len addr) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(executing_stack_floor a ev rec St)as Floor.
intros Sponge owns Tabs addr AddrLo Top Piece.
destruct(below_slot a ev rec addr Fr Gap St Top)as(Clear & Hand & LiveCell).
refine(simple_target_cell frame_dispatch_call a a u ev rec 71 addr (or_introl eq_refl) (reached_root _ _) Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _ (f_equal (@memory_globals _) E) LiveCell)as I.
destruct(readable_target_frame bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & CapEnd & _).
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
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & SpBound & Cap).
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
pose proof(outer_tables a en bs tx msg fence first owns Tabs Dom B Keys (fun q H=>Words q(or_introl H)))as Re.
pose proof(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Get ltac:(lia) Sponge target Query Arg (proj2 EnIx) owns Re addr (conj AddrLo Piece))as Kept.
exact(below_cell z ev rec addr _ Top Stack (eq_trans Kept(proj2(proj2 Q)))).
Qed.
End QaQ4.

Module QadD.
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
Import Qm9 Qit QmQ QsA QiY Qas QY QU Qd5 Qde Qdm Qap QaT Qbf QbF Qdl QaK QAR QbA QaR QcQ Qai Qer Qct QJ Qac Qag Qii Qr1 Qae1 QaQ4 QtJ QoC QmD QLx QMx Qqa Qrz Qdw Qhg Qaa QN Qam Qar QG QbD Qaz Qad Qdp Qae.
Import Q6Z QaAs.
Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Definition history_after_self (s:state 64 HostMemory.HostMemory) lower:=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->Keep a b).

Theorem history_self_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
history_after_self head lower ->
history_table_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Key (Bl & End & Gap & Arr & Floor) Sponge Query EmptyHead Heads (Fin & Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16).
{ intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|].
destruct(N.eq_dec(cell_nat a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_ & ev & rec & Fr & Small & Space & St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:active_child head ev)by(unfold active_child;now rewrite <-Gl).
specialize(EmptyHead ev EvH);unfold cell_nat,gas_cell in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) & _ & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _).
pose proof(receipt_lookup_indexes a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Tables (proj2(proj1 Live)) ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fm & Mf & Fh & _).
destruct Bound as(hp & parts & records & zones & index & H & Frozen & Span).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own & Lo & Hi).
pose proof WordIn as(Low & High);change(w2n heap_limit)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P (reached_trans _ _ _ _ _ _ Root At) Fetch E ltac:(lia) Entry Fr Space Ix
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Sponge owns R addr ltac:(lia) ltac:(lia) _).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End QadD.

Module Qa6a.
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
Import QpE Qaw QaA Qpu QaA6 QbIh QaOf Qas QY QT QQQ QU QOk QdR QZ Qaq QaK QQ QcQ QJI Qbz Qac QbE Qhq Qbx QzQ QaQ QN Qam Qar Qc7 QhI Qad Qb2 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Lemma history_address_keeps {F}(s t:state 64 F) ev r hp addr ret bs tx msg fence first (owns:word 64->N->Prop):
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
runtime_tables_owning s bs tx msg fence first owns ->
forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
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
intros p len x Own Cell.
refine(eq_trans(f_equal(fun z=>memory z x)(eq_trans EndFrame Inner))_).
exact(proj1(proj2(warm_set_owned en fin bs tx msg fence first r hp addr (n2w 1) rv owns BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first owns eq_refl Init) (or_introl S152)
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) Hp (or_intror(conj High Fit)) eq_refl eq_refl eq_refl SetCall))p len x Own Cell).
Qed.

Lemma history_after_keeps {F}(s t:state 64 F) ev r hp addr c ret bs tx msg fence first (owns:word 64->N->Prop):
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
runtime_tables_owning s bs tx msg fence first owns ->
forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)EndFrame)_).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
refine(eq_trans(f_equal(fun z=>memory z x)Inner)_).
exact(history_address_keeps en fin ev r hp addr rv bs tx msg fence first owns Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR (owning_state_frame s en bs tx msg fence first owns eq_refl Init) p len x Own Cell).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;reflexivity.
Qed.

Lemma history_warm_keeps {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns /\
forall p len x,owns p len ->contained_word p len x ->memory t x=memory s x.
Proof.
intros M Original Name C0 E owns Rt.
pose proof Original as(N & Ix & LF & LH);pose proof Name as Addr;pose proof C0 as C.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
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
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
{ destruct(QbIh.bal_warm_regions s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Original Name C0 E owns Rt)as(more & Final & Sub).
exact(runtime_table_restriction t bs tx msg fence first more owns Sub Final). }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)Ft)_).
exact(history_after_keeps en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
BsR TxR MsgR (owning_state_frame s en bs tx msg fence first O eq_refl RO) p len x (or_introl Own) Cell).
Qed.
End Qa6a.

Module Qamz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QdZ Qpu QlA QanF Q0k QaAK QVW QaA6 Qas Qel QU Qm6 Qpy Qav Qap QZ Qaq Qcj Qak Qmg Qi5 Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai Qct QJ QhL Qac QaHy Qa6a Qaa QaQ QN QpO QG Qxl QsN Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

 
Section Prefix.
Context {F:Type}(origin:state 64 F)(bs tx msg fence first addr:word 64).
Definition read_watch (s:state 64 F):=
memory s addr=memory origin addr /\
exists owns,runtime_tables_owning s bs tx msg fence first owns /\QsN.tracked owns bs addr.

Lemma watch_forward s t:
preserves_regions s t bs tx msg fence first ->memory t addr=memory s addr ->
read_watch s ->read_watch t.
Proof.
intros Pass Eq (Prev & owns & R & Low & p & len & O & Cell).
destruct(Pass owns R)as(more & T & Incl);split;[exact(eq_trans Eq Prev)|].
exists more;split;[exact T|split;[exact Low|exists p,len;exact(conj(Incl p len O)Cell)]].
Qed.
Lemma watch_frame x y:state_frame y=state_frame x ->read_watch x ->read_watch y.
Proof.
intros E;apply watch_forward;[exact(regions_frame x x y bs tx msg fence first E ltac:(intros O R;exists O;auto))|].
exact(f_equal(fun z=>memory z addr)E).
Qed.
Lemma watch_operand x y:w2n addr+8<=scratchStart ->operand_heap x y ->read_watch x ->read_watch y.
Proof.
intros Lim Op;apply watch_forward.
- exact(regions_operand x x y bs tx msg fence first Op ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(proj2 Op))addr Lim).
Qed.
Lemma watch_stack stmt s t ev rec fuel r:
w2n addr+8<=scratchStart ->checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->read_watch s ->read_watch t.
Proof.
intros Lim Static M Fr St Run Flow;apply watch_forward.
- exact(regions_stack stmt s s t ev rec fuel r bs tx msg fence first Static M Fr St Run Flow ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr St Run Flow))addr Lim).
Qed.
End Prefix.

Theorem history_account_tail input ctxt s0 k fb T chg (ext:bool) h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start fb h ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
let Rows:=read_watch h bs tx msg fence first addr in
(ext=true ->forall en z v aa ak,
reached QG.entry_call start (account_lookup_body ext) en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Rows en ->startup_stack z ev rec /\Rows z) ->
Rows t.
Proof.
intros D start Shape Ct Ch Root Lim Init Bh Sponge U P Run Good Low Rows Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(watch_operand h bs tx msg fence first addr h t Lim Done Init)|apply(watch_frame h bs tx msg fence first addr l1 t F1)].
pose proof(watch_operand h bs tx msg fence first addr h u1 Lim Keep1 Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(watch_frame h bs tx msg fence first addr l2 l1 F2).
pose proof(watch_operand h bs tx msg fence first addr u1 u2 Lim Keep2 Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(watch_operand h bs tx msg fence first addr u2 l2 Lim Done Rows2)|apply(watch_frame h bs tx msg fence first addr l3 l2 F3)].
pose proof(watch_operand h bs tx msg fence first addr u2 u3 Lim Keep3 Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(watch_stack h bs tx msg fence first addr chg u3 l3 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Lf Rows3). }
pose proof(watch_stack h bs tx msg fence first addr chg u3 u4 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Rows u5).
{ destruct Rows4 as(K & owns & R & Tr).
destruct(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(New & Keep).
split;[|exists owns;auto].
destruct Tr as(_ & ptr & len & O & Cell);exact(eq_trans(Keep ptr len addr O Cell) K). }
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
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
apply(watch_frame h bs tx msg fence first addr last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root In)as Site.
assert(RowsE:Rows en)by exact(watch_frame h bs tx msg fence first addr u5 en eq_refl Rows5).
assert(HZ:startup_stack z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site ltac:(lia) Ben Kaddr Body RowsE).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(watch_forward h bs tx msg fence first addr en z _ _ RowsE).
exact(proj1(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben))))) Sponge _ Kp Kb Kaddr)).
destruct RowsE as(_ & owns & R & Tr).
exact(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Body ltac:(lia) Sponge _ (or_introl(or_intror(conj Hi Fit))) Kaddr (proj1(proj2(proj2(proj2 Ben)))) owns R addr Tr). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(watch_stack h bs tx msg fence first addr T u6 last ev rec 3 r Lim Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf
(watch_frame h bs tx msg fence first addr z u6 eq_refl (proj2 HZ))).
Qed.
End Qamz.

Module QbJw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdu Qaw Qfy Qbl QaA QE8 QT QQQ QU Qba Qavw QcS Qbg QFS Qsl QQ Qcz Qat QJI Qab Qbp Qag QTH Qhq QPQ QaH QaQ QN Qam Qaz QaJ Qao QaS Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.

Theorem history_code_word {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns /\
forall ptr len a,owns ptr len ->w2n buf+64<=w2n a ->contained_word ptr len a ->memory t a=memory s a.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Prefix).

assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(owning_data_same s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(owning_data_same s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(owning_storage_key_frame entry z bs tx msg fence first O
(owning_state_frame en entry _ _ _ _ _ _ eq_refl Pre) BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(owning_linked_transaction_read_mark u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h (owning_state_frame z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia) Mu Key Write)as(Imid & _ & Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+ exact(runtime_table_restriction t bs tx msg fence first O owns(fun b len I=>or_introl I)
(owning_data_same mid t _ _ _ _ _ _ Imid All D B)).
+ intros ptr len a Part High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a (or_introl Part) Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
right;unfold contained_word in Cell;lia.
Qed.
End QbJw.

Module QbJx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qy0 Qpu Qa27 Qa8s Qc1 Qas QT QU QaEo Qap Qak QL8 QL7 Qi5 Qsl QQ QcP Qa6 Qab Qai QJ QhL Qg2 Qac Qamz QbJw QaHy Qaa QaH QN QG Qaz Qao Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem history_ext_watch input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall origin addr,w2n(block_key_address bs)+64<=w2n addr ->
read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Hi Fit Run origin addr Above Watch.
assert(Mode:lookup_key ex bs tx target)by(left;auto).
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
pose proof(launch_account_packet (fun _ _=>True) input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front & owns & R & Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_getter_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge target (or_introl(or_intror(conj Hi Fit))) Kaddr
(conj RMen(conj(linked_cache_state_frame ex en _ _ eq_refl C)Idxen)) owns R addr Tr)as Kept.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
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
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order) Me2 Sk Body2)as Keep.
destruct(Keep owns (preserve_reservations_frame z en2 bs tx msg fence first eq_refl owns Rz))as(R2 & Words).
apply(watch_frame origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
apply(watch_frame origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_ & ptr & len & O & Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End QbJx.

Module QcfI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QaAK QZ7 QbXC QaA6 Qnc Qas Qel QY QU Qav Qcj Qcq Qak Qmg Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai QJ Qac Qamz Qa6a Qbx Qaa QN QG Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem history_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\read_watch h bs tx msg fence first addr t \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\read_watch h bs tx msg fence first addr u /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Lim Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(copy_binding_cells h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;exact(conj Done(watch_operand h bs tx msg fence first addr h t Lim H Init)). }
pose proof(watch_operand h bs tx msg fence first addr h u3 Lim H3 Init)as W3.
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(Qamz.watch_frame h bs tx msg fence first addr l3 t F3
(Qamz.watch_stack h bs tx msg fence first addr copy_charge u3 l3 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(Qamz.watch_stack h bs tx msg fence first addr copy_charge u3 u4 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Logic.I W3)as W4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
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
destruct W4 as(Prev & owns & R & Tr).
destruct(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc")
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 owns R)as(Post & Keep).
split;[|exists owns;auto].
destruct Tr as(_ & ptr & len & O & Cell);exact(eq_trans(Keep ptr len addr O Cell)Prev).
Qed.
End QcfI.

Module QcfJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QZ7 Q1G QbgF QpA Qnc Qel QY QT Qxe Qig Qa8c QZ Qcq QEs Qa4 Qlo QbC QqL QQ QcQ Qea QqO Qxu Qab Qan QJ Qbt Qag Qamz Q7Y QN QpO QeH QG QgD Qad Qao Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Lemma history_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n addr+8<=scratchStart ->read_watch o bs tx msg fence first addr x ->
read_watch o bs tx msg fence first addr t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Lim W;refine(watch_forward o bs tx msg fence first addr x t _ (Low addr Lim) W).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp & _ & _ & _ & H & A & Max & _).
refine(owning_heap_frame x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+ unfold heap_ptr_at;rewrite(K (strlit "heap_ptr") ltac:(cbn;tauto));exact H.
+ intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
Qed.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Hypothesis Lim:w2n addr+8<=scratchStart.
Definition history_copy_end_inv (x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\cellP x ev rec addr(memory h addr).

Lemma history_buffer_end (x z:state 64 F) args p ls rt r:
panSem.code x=guest_table ->history_copy_end_inv x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->history_copy_end_inv z.
Proof.
intros Cy (J & Buf & Cell) Span En Body Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(rj_window_write x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(buffer_fields_transfer x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold gas_cell;apply High;unfold buffer_offset in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(below_cell z ev rec addr _ Lim (proj1(proj1 Jz)) (eq_trans(Low addr Lim)(proj2(proj2 Cell)))).
Qed.

Lemma history_copy_end (x z:state 64 F) r:
mapped x ->history_copy_end_inv x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->history_copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=history_copy_end_inv).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & K);exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(history_buffer_end u y args p ls rt o (proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ (reached_root _ _)B E Lf).
- destruct(Guard _ _ (reached_root _ _)B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(phrase_cell copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap (proj1(below_slot y ev rec addr Fr Gap (proj1(proj1 I)) Lim)) K R Lf).
Qed.
End Window.
End QcfJ.

Module Qc0B.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qpu QZ7 Qa8b Qa5F QaXI QaY6 Q1G Qbz4 Qas QY QT QU Qm6 Qpy Qig QWp Qap QZ Qcq Qak Qa4 Qlo QqL Qom QaRU QQ QcP Qa6 QcQ Qab Qai Qan QJ Qag Qamz QcfI QcfJ QbJx Q7Y Qbx Qaa QN QG QgD Qaz Qao Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem history_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=function_body guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->copy_ready h ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n(block_key_address bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t /\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Above Lim Init Run Good Low.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(history_copy_charge input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Lim Init Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(conj(proj1(proj2(proj1 Done)))(below_cell t ev rec addr _ Lim (proj1(proj1(proj1(proj2(proj1 Done)))))(proj1(proj2 Done)))). }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(history_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Lim WatchX)as WatchY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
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
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia) Sponge Fr Gap Q RM Idx Order Kaddr (or_introl(conj Hi Fit)) Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:writer_seen fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;apply HighZ.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(Qamz.watch_frame h bs tx msg fence first addr y en Frame WatchY)as WatchEn.
pose proof(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia) Sponge RM CodeCache Idx Order Kaddr Hi Fit Body h addr Above WatchEn)as WatchZ.
pose proof(below_cell z ev rec addr _ Lim (proj1(proj1 Jz)) (proj1 WatchZ))as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Ready h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }
destruct(history_copy_end h root stack ev rec tail l bs tx msg fence first addr N Lim u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))
Span Tail Good)as(Last & _ & Field).
exact(conj(rj_frame fin t h root stack ev rec tail l bs tx msg fence first N (eq_trans F Ft) Last)
(cellP_data fin t ev rec addr _ (f_equal (@memory_globals _) (eq_trans F Ft)) Field)).
Qed.
End Qc0B.

Module QaMc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qpu Qc1 QaO5 Qh3 Qiy Qap QaT Qak QqL Qef QQ QcP QcQ QbO QjA Qab Qai QJ Qamz Q7Y QadO Qhf Qaa QN QEg QG.
Import QWp QbJx Qaz Qa6 QZ Qae.
Import BBCopy QaK Qac Qcq Qc0B.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.

Theorem history_account_cell input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->copy_ready s) ->placed_frame_buffer s ev ->
reached QG.entry_call start frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
storage_key_order bs tx ->forall addr,w2n(block_key_address bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch s bs tx msg fence first addr s ->memory t addr=memory s addr.
Proof.
intros D start Kind Copy Buf At U V Floor N X0 R0 Ix L Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(executing_stack_floor s ev rec St)as Lo.
intros Order addr Above Lim Watch.
destruct(below_slot s ev rec addr Fr Gap St Lim)as(_ & Hand & _).
assert(Byte:List.In op simple_ops)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
refine(simple_target_cell frame_dispatch_call s s t ev rec op addr Byte (reached_root _ _) Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Site Eq Run Good.
pose proof(Qaa.reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Call Run)as Ty0.
assert(Ty:lower<=clock y)by lia.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(Init:read_watch h bs tx msg fence first addr h).
{ destruct Watch as(_ & owns & Rw & Tr).
split;[reflexivity|exists owns;exact(conj(preserve_reservations_frame s h bs tx msg fence first Eq owns Rw)Tr)]. }
destruct Kind as[Kind| ->].
2:{ pose proof(Copy eq_refl)as Ready.
assert(BufH:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
rewrite <-(f_equal (@memory _ _) Eq:memory h=memory s).
exact(proj2(history_copy_handler input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Visit Rh Order BufH Bh Floor U V Above Lim Init Run Good Ty)). }
assert(I:rj_inv h ev rec tail l bs tx msg fence first y).
{ destruct Kind as[->|[->| ->]].
* exact(balance_rj input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
* exact(extcodehash_rj input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
* exact(extcodesize_rj input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
}
refine(below_cell y ev rec addr _ Lim (proj1(proj1 I)) _).
transitivity(memory h addr);[|exact(f_equal(fun x=>memory x addr) Eq)].
destruct Kind as[->|[->| ->]].
- refine(proj1(history_account_tail input ctxt s0 k _ bal_tail bal_charge false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_balance_shape (proj1 account_tails_checked) account_charge_checked Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ Qpu.hash_tail bal_charge false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_extcodehash_shape (proj2 account_tails_checked) account_charge_checked Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ size_tail size_charge true h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_extcodesize_shape (proj1 size_checks) (proj2 size_checks) Visit Lim Init Bh Floor U V Run Good Ty _)).
intros _ en z v aa ak Hit TimeZ Ben Kaddr Body We.
destruct Ben as(_ & Ien & _ & (RM & Cache & Idx) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
+ pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
Hit U V TimeZ Floor N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
+ exact(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
Hit U V TimeZ Floor RM Cache Idx Order Kaddr Hi Fit Body h addr Above We).
Qed.
End QaMc.

Module QbN0.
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
Import Qaw Qfy QaGB Qc1 QaC7 QaFS QaDP Qan3 QaOf QwC Qgh Qc5 QY QT QvB Qqq QcS Qsj QsY Qxc Qaq QakC QkO Qa4 Qlr QzU Qom QuN QaUX Qef QQ Qa6 Qg0 Qa9 QeT Qat QRw Qxu Qab QaB QeM Qan QJ Qac Qb5T QbE Qhq QaH Qqy QaQ QN Qam Qar Qa7 Qxl Qaz Qbv QzP QaJ Qad Qau Qae.
Import Quj.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 
Definition history_buffer_reservations {F}(x y:state 64 F)bs tx msg fence first (sel:word 64->N->Prop):Prop:=
forall X,runtime_tables_owning x bs tx msg fence first X ->
runtime_tables_owning y bs tx msg fence first X /\
forall b len a,X b len ->sel b len ->w2n(block_key_address bs)+64<=w2n b ->contained_word b len a ->memory y a=memory x a.

Lemma history_buffer_reservations_frame {F}(x y:state 64 F)bs tx msg fence first sel:
state_frame y=state_frame x ->history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(preserve_reservations_frame x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal (@memory _ _) E:memory y=memory x).
Qed.

Lemma history_buffer_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first sel:
history_buffer_reservations x y bs tx msg fence first sel ->
history_buffer_reservations y z bs tx msg fence first sel ->
history_buffer_reservations x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry & I);destruct(B X Ry)as(Rz & J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.

Lemma history_buffer_reservations_low {F}(x y:state 64 F)bs tx msg fence first sel:
preserves_reservations x y bs tx msg fence first ->
(forall a,w2n(block_key_address bs)+64<=w2n a ->w2n a+8<=w2n heap_limit ->memory y a=memory x a) ->
history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b len a O S L (Lo & Hi);destruct(Fit b len O)as(_ & _ & Bound);apply K;lia.
Qed.
 
Lemma history_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
history_buffer_reservations c t bs tx msg fence first (fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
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
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(gas_cell e msg 160=Word(table_address b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
assert(Q:warm_query b hp(block_key_address bs)).
{ right;refine(allocated_region_supplies_resident_query hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size (-> & ->) Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_ & _ & _ & _ & TF & FM & _).
pose proof(proj2 Order)as BT.
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Pre:preserves_reservations c e bs tx msg fence first).
{ refine(buffer_reservations c e (n2w 88) bs pl rows n bo arr tx log builder msg fence first Rx
(N.le_refl 88) _ Order G1 D1 B1 (fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(history_buffer_reservations_trans c e _ bs tx msg fence first (fun _ _=>True) (history_buffer_reservations_low c e _ _ _ _ _ _ Pre _) _).
{ intros ptr LoP _;apply U1;right;lia. }
refine(history_buffer_reservations_trans e u2 _ bs tx msg fence first (fun _ _=>True) _ (history_buffer_reservations_frame u2 _ bs tx msg fence first (fun _ _=>True) Final)).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations e bs tx msg fence first base X Re RX)as Tables.

assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(warm_query_owned e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables
(or_intror Field) Tb2 Hp Q T K V Run2)as(Post & Keep & _).
split;[exact(runtime_table_restriction u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc (or_intror Hit) Cell).
Qed.
Theorem history_load_writer {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:
let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
load_writers f=true ->lreach(function_body guestFn_op_sload)h site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(RM:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first)
by exact(proj1(P _ (proj1 Links))).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _ (lreach_reached _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->Pass x z).
{ intros G W;refine(history_buffer_reservations_low x z _ _ _ _ _ _ (buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _) _).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold load_writers in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia) At Here En Body Flow)as(G & W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:evm_quiet_fn f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sx
ltac:(pose proof(w2n_lt tx);lia) Body)as(G & _ & _ & _ & W & _).
exact(Buf G(or_intror W)).
+ pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB (All _ _ (reached_root _ _)) Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
refine(history_buffer_reservations_trans x c z bs tx msg fence first _ (history_buffer_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
pose proof(history_warm_storage c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia) Mx Fr (proj1(proj1(proj1(proj1 Bank)))) Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order (rt_same x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl) Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post & Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+ exact(Get eq_refl v eq_refl).
Qed.
Definition history_load_words {F}(x z:state 64 F)bs tx msg fence first (sel:word 64->N->Prop):=
forall X,runtime_tables_owning x bs tx msg fence first X ->
forall b len addr,X b len ->sel b len ->w2n(block_key_address bs)+64<=w2n b ->contained_word b len addr ->
memory z addr=memory x addr.

Theorem history_load_body {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:
let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->Pass h x ->history_load_words x z bs tx msg fence first sel) ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->
qbb h ev rec t /\history_load_words h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
 
set(Done:=history_load_words h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:qbb h ev rec t /\I t).
2:{ destruct End as(Stack & End);split;[exact Stack|]. destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ (or_introl(history_buffer_reservations_frame h h _ _ _ _ _ _ eq_refl)) Q Run Good).
- intros x z E D B [Prior|Result];[left|now right].
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior (history_buffer_reservations_low x z _ _ _ _ _ _ _ _)).
+ intros owns R;refine(runtime_tables_heap_frame x z _ _ _ _ _ owns R D B _ _).
* intros k _;now rewrite(f_equal snd E:globals z=globals x).
* intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+ intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At (Bank & Prior) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj (proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior (history_buffer_reservations_low x z _ _ _ _ _ _ _ (fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp & _ & _ & _ & Hp & A & Lim & _).
refine(owning_heap_frame x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z (site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow) Bank [Prior|Result] Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(high_keys_banks h x z ev rec Fr Gap Keys Words (proj1 Bank)(proj2 Bank))as Bz.
pose proof(load_exit_words h t x z ev rec site args body ls rt o v M Fr (proj1(proj1(proj1 Bz))) Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx & Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold contained_word in Cell;lia. }
left;refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior
(history_load_writer sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End QbN0.

Module QcFy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qaw QaGB QVV QRH QkM Qc1 QaC7 QaDP Qbqa QakA QT QBA QajR Qdm Qsj QaT Qaq Qak Qtm QSC QkO Qom Qef QQ Qab Qai QSt Qan QJ Qac Qag Qkf Qv8 QbN0 Qboc QaPk Qaa QN Qam Qa7 QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition history_load_reads (s:state 64 HostMemory.HostMemory) lower bs tx msg fence first ev rec (sel:word 64->N->Prop):=
let Pass:=fun x y=>history_buffer_reservations x y bs tx msg fence first sel in
forall g,reached frame_dispatch_call s(function_body guestFn_op_sload)g ->state_frame g=state_frame s ->
forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)g site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lower<=clock z ->qbb g ev rec x ->Pass g x ->history_load_words x z bs tx msg fence first sel.

Theorem dispatch_history_reads input ctxt s0 k lower sys ev rec (sel:word 64->N->Prop) bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
executing_stack_state sys ev rec ->frame_record ev ->
linked_driver_memory sys bs pl rows n bo arr tx log builder msg fence first ev a b ->
receipt_cache_owner sys bs pl rows n bo arr tx log builder msg fence first ->
cache_clear_of sel sys ->(forall base len,sel base len ->24<=len /\w2n base+len<=w2n first) ->
history_load_reads sys lower bs tx msg fence first ev rec sel.
Proof.
intros D start Site U P Cut St Fr L Owner Disjoint Sizes.
intros h At E x z site args bd ls rt v Lex Call En Run _ _ _.
intros X RX base len watch Own Pick High Cell.
destruct(Sizes base len Pick)as(SizeB & TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(h0 & old & fresh & warm & Ptr & _ & Bound & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k sys D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k sys _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same sys h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals sys)by exact(f_equal (@globals _ _) E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(lreach_code _ _ _ _ (proj1 Mh) Lex)as C.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(function_body guestFn_op_sload)h read_storage_body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }

destruct(receipt_cache_at_dispatch input ctxt s0 k sys bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)
as(_ & ws & item & Low & Work & _ & _ & _ & Prefix & _).
pose proof(Disjoint ws item(proj1 Prefix)base len Pick)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
assert(PreH:cache_prefix (state_frame h) ws item kb bs pl rows n bo arr tx log builder msg fence first)by(rewrite E;exact(cache_frame_eq sys (state_frame sys) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)).
pose proof(cache_prefix_frame (state_frame h) h ws item kb bs pl rows n bo arr tx log builder msg fence first PreH ltac:(lia) Space Order eq_refl eq_refl eq_refl (fun _ _ _ _=>eq_refl))as Input.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia) Space)as Ready.
destruct(QaC7.sload_calls_cached h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia) Space Sk Order Ready x site (strlit "get_storage") args Lex Call (or_intror eq_refl))as((Mx & Rx & (_ & Skx) & _) & Out).

pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
pose proof Order as(KeyLo & KeyHi).
refine(storage_read_word (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(unfold contained_word in Cell;lia) _ _ Run).
- intros u Ru Gu Du Bu Wu.
pose proof(preserve_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ eq_refl X RX)as RT.
pose proof(buffer_reservations (set_locals ls(dec_clock x)) u (n2w 88) bs pl rows n bo arr tx log builder msg fence first Rx'
(N.le_refl 88) ltac:(change(216<=w2n bs);lia) Order Gu Du Bu (fun p _ _ H=>Wu p H) X RT)as RTu.
set(base_regions:=message_table_regions bs pl rows n bo arr tx log builder fence first).
exists (fun p n=>base_regions p n \/X p n),base,len.
split;[exact(join_reservations u bs tx msg fence first base_regions X Ru RTu)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site (reached_trans _ _ _ _ _ _ At Enter) U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(lreach_reached _ _ _ _ Inside))as ToY.
assert(Ph:heap_ptr_at h h0)by(unfold heap_ptr_at;rewrite G;exact Ptr).
destruct(sload_witness_floor h y h0 (proj1 Mh) Ph Bound ToY)as(top & Htop & Grow & Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(cached_key_frame x (set_locals ls(dec_clock x)) ws item bs pl rows n bo arr tx log builder msg fence first
(Out eq_refl ws item Input) Apart Order eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Layout.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder msg fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter) Apart Layout Skx Order Inside (conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Cache).
unfold heap_ptr_at in Htop,Heap;rewrite Htop in Heap;injection Heap as <-.

split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _ (conj _ _))))));try lia.
intros u m c l (-> & ->) Hit;exact(Sep c l Hit).
Qed.
End QcFy.

Module QblR.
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
Import Qc1 QT Qah QBA QAv QaHc Qh3 Qiy QaT Qaq Qcq Qak Qbb Qtm QSC Qom QuN Qef QQ QcP Qab Qai Qdc Qan QJ Qag Qkf Qv8 QbN0 QcFy QavZ Q7Y QadO Qaa QN Qa7 QG Qaz Qbv Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Theorem history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->placed_frame_buffer s ev ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
forall sel,cache_clear_of sel s ->(forall base len,sel base len ->24<=len /\w2n base+len<=w2n first) ->
history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
pose proof(proj1(receipt_load_from_owner input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner))as Head.
assert(Get:history_load_reads s lower bs tx msg fence first ev rec sel).
{ refine(dispatch_history_reads input ctxt s0 k lower s ev rec sel bs pl rows n bo arr tx log builder msg fence first a b D Site U P _ (proj1 X) Fr L Owner Clear Sizes).
rewrite Run;exact Time. }
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(dispatch_cache_of_head input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(dispatch_cache_frames input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached frame_dispatch_call s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
intros owns R ptr len addr Own Pick Above Cell.
destruct(Sizes ptr len Pick)as(_ & Bound).
pose proof Cell as(_ & End);change(w2n heap_limit)with scratchStart in Lim.
assert(Below:w2n addr+8<=scratchStart)by lia.
destruct(below_slot s ev rec addr Fr Gap St Below)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 addr ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(linked_driver_same_data s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(qbb_frame s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg & _) & Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal (@globals _ _) E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(function_body guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
assert(Post:qbb g ev rec y /\history_load_words g y bs tx msg fence first sel).
{ refine(history_load_body sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg) _ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(function_body guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Enter) Run Body)). }
apply(below_cell y ev rec addr _ Below (proj1(proj1(proj1 Post)))).
rewrite(proj2 Post owns (preserve_reservations_frame s g _ _ _ _ _ E owns R) ptr len addr Own Pick Above Cell).
exact(f_equal(fun x=>memory x addr)E).
Qed.

Theorem history_sload input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->placed_frame_buffer s ev ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
forall sel,cache_clear_of sel s ->(forall base len,sel base len ->24<=len /\w2n base+len<=w2n tx) ->
history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
refine(history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
D Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear _).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & _ & _ & Thp & Fm & Size & _).
intros base len Pick;specialize(Sizes base len Pick);lia.
Qed.
End QblR.

Module Q3P.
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
Import QkF Qcx QkM QhY Qalp Qim QE7 Qas Qv6 QpJ Qyb QaE QbL Qkf QZF QnH QpP QacE Qhf QaQ Qam Qar.
Import Qrl Qv8.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_store_bundle_region (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb (sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b /\w2n b+len<=w2n first))) ->
w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder ((w0 & i0 & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
Own Clean Ends Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
set(X:=fun b len=>sel b len \/cache_regions ws item b len).
assert(Clear:forall q,List.In q inner ->apart_from X q).
{ intros q I.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ destruct(Ends b len W)as[Old|[From To]].
2:{ pose proof(proj2(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)
fence (w2n first-w2n fence) d size (or_introl(or_intror(conj eq_refl eq_refl))) Seg)as Sep.
unfold segment_apart in *;lia. }
left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
destruct(N.lt_ge_cases lo (w2n b+len))as[Large|Small].
- apply(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+ pose proof(cache_slot_below_block s ws bs item Cache Place);lia.
+ right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
assert(Base:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner).
{ destruct Prev as(pr & Data & Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low (Floor p RegP))]. }
split;[exact Own|].
exists item,address,inner.
exact(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj(Clean ws item Cache)(conj Base Clear))))).
Qed.

Theorem history_store_bundle (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb (sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->
w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder Storage Own Clean Ends.
exact(history_store_bundle_region s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Own Clean (fun b len W=>or_introl(Ends b len W))).
Qed.
End Q3P.

Module QcfK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qju QT Qax Qcd Qf2 QgR QSt Qan QJ QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import SourceSemantics Parameters.
Import list.
Import Qbqa QakA QkM QVV Qcx Qboc QaPk QaT Qai QG Qc9 Qar Qa6 Qbv Qaz QY QQ Qak Qab Qaa Qa7 QaH Qdh.
Import ListNotations.

Import QceJ Qaw Qrl QaGB Qc1 Qam Qaro QaQ QZ Qas.
Import lemmas.
Theorem history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
216<=w2n bs ->runtime_tables_owning c bs tx msg fence first X ->
X base len ->w2n(block_key_address bs)+64<=w2n base ->contained_word base len watch ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
assert(RM:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first)
by(exists hp,o,f,w;exact R).
refine(storage_read_word c t bs pl rows n bo arr tx log builder msg fence first watch v M RM Sk Order
ltac:(unfold contained_word in Cell;lia) _ _ Run).
- intros x Rx G Dm B W.
pose proof(buffer_reservations c x (n2w 88) bs pl rows n bo arr tx log builder msg fence first RM
(N.le_refl 88) Floor Order G Dm B (fun p _ _ H=>W p H) X RT)as RTx.
set(base_regions:=message_table_regions bs pl rows n bo arr tx log builder fence first).
exists (fun p n=>base_regions p n \/X p n),base,len.
split;[exact(join_reservations x bs tx msg fence first base_regions X Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- destruct RT as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Own)as(_ & Size & End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact End.
Qed.
End QcfK.

Module QbxB.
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
Import Qalp Qabi Qc1 QakA QLQ QE7 Qas QT QU QpJ QaT QaE Qa6 Qai QJ Qc9 QWC Qkf QbYV QnH Qcfx Qrl QUO QN Qam Qar QG Qaz Qbv Qad.
Import Qbos QcfK QbYA QaPk Qhf QkM.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=function_body guestFn_get_storage_original \/
(body=read_storage_body /\w2n(block_key_address bs)+64<=w2n log /\remaining_links c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion c t /\
forall base len watch,X base len ->w2n(block_key_address bs)+64<=w2n base ->
contained_word base len watch ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
destruct(store_read_motion_bundle body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next & Move).
split;[exact Next|split;[exact Move|]].
intros base len watch Own High Cell.
destruct Init as(RT & item & address & inner & (Place & Cache) & _ & _ & Clear & _).
pose proof(cache_slot_below_block c ws bs item (proj1 Cache) Place)as(_ & Bound).
assert(Low:w2n ws<=w2n base)by(destruct Order;lia).
assert(Sep:apart_from(watched_region base len)item).
{ intros u m d size (-> & ->);exact(Clear base len Own d size). }
destruct Choice as[->|(-> & _ & _ & Sk)].
- exact(original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
addr v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- exact(history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache Sk Order ltac:(lia) RT Own High Cell Run).
Qed.
End QbxB.

Module Q36.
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
Import Qaw QOU Qc1 QRz QT QU Qap Qak QGZ QQ QcP Qtl Qp3 QNF Qab Qai QJ Qhq Qpa Qaa QFH QaH QaQ QFw QN Qam QG QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem history_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,((account_key_phase true s tx key /\account_block_key s bs key) \/
(table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key)) ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X /\frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(Result:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O bs s t).
{ destruct Kind as[(Kp & Kb)|(Kp & Kb)].
- exact(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88). }
destruct Result as(_ & Own & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Own)|].
intros a (Lo & b & len & R & C).
apply Keep;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.
End Q36.

Module Qcqq.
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
Import Qjw Qbs5 Qc1 QbYn QY QU QpJ QaE QQ QbL QbNy QaQ Qam Qar QayY QaJ Qbe QaS Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem history_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning s bs tx msg fence first X ->
(forall q,List.In q items ->apart_from X q) ->
forall base len watch,X base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory en=memory s).
refine(selected_packet_words en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
(preserve_reservations_frame s en bs tx msg fence first Entry X RX) Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ right;exact High. }
intro Miss.
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(created_outer_query en bs tx msg fence first hp outer target
(created_key_keep s en bs tx msg fence first target
(preserve_reservations_frame s en bs tx msg fence first Entry) Created) (proj2 Slot) H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(preserve_reservations_frame s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell en tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique en hp top outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qcqq.

Module QcfL.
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
Import Qcx Qjw QhU Qa4v Qa9M Qvb QOU Qalp Qc1 QaL4 QFl QaMF Qas QT QU Qsj Qap QpJ Qyb QaT Qak QaE QQ QcP Qtl Qp3 QTk Qab Qai QJ Qc9 QhL Qag QYd Qb6p QpP Qhf Qpa Qaa QaH QaQ QN Qam Qar QG QaJ Qdp Qae.
Import QY.
Import QaJ4 Q36 Qcqq QsN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem history_write_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
floored_rows s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
w2n kb+128<=w2n log ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
forall base len watch,X base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory t watch=memory s watch.
Proof.
intros D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time base len watch Own High Cell.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr & (rn & Count & Cap & Dir & Hist & Tables & _) & _).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>floored_rows x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(rows_frame_step s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target /\account_block_key account bs target \/
table_resident_key_at account tx 8 20 target /\table_resident_key_at account bs 72 20 target).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- right;exact(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)
(read_indexes_state_frame s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Mode Arg Ta)as Pass.
assert(Both:R after /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
split.
{ exact(resident_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target Kp Kb Arg Rc). }
left.
apply(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame)).
exact(created_key_keep account after bs tx msg fence first target (fun Y R=>proj1(Pass Y R)) Ca).
- split.
{ exact(optional_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Rc). }
right;exact Pos. }
destruct Both as(Ra & Pos).
destruct(Pass X (preserve_reservations_frame s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn2 & _ & _ & (hp & outer & members & _ & _ & Id & (Ts2 & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
assert(Stable:memory after watch=memory account watch).
{ apply Keep;split;[unfold contained_word in Cell;lia|exists base,len;auto]. }
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory account=memory s),
<-Stable,<-(f_equal (@memory _ _) Frame:memory en=memory after).
exact(history_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address (w2n tx) items target ret X
Me (storage_buffer_rows en bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first (w2n tx) items ltac:(lia) Re) B L Ad K Ox Pos Tail (preserve_reservations_frame after en _ _ _ _ _ Frame X RaX)
Away base len watch Own High Cell).
Qed.
End QcfL.

Module Qbrf.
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
Import QkH QaBA Qjw Qapw Qc1 QaUN QjU Qas QY QT Qap QaT Qaq Qq1 Qi5 QQ Qtl Qp3 Qai Qan QJ Qc9 QhL QaRT QaLt Qrl QUO Qb6q Qaa QaH QN Qa7 QG Qae.
Import QWC Qbah.
Import QcfL QaE Qam Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall base len watch,X base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory z watch=memory x watch.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L (Input & Mode0) Run Time Bundle.
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
pose proof(store_operand x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Bundle)as Init.
pose proof Init as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _) & _).
pose proof(read_indexes_state_frame x s bs tx eq_refl (proj1 Input))as Ix.
pose proof(proj2(setter_mode_keep x s bs tx msg fence first (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(preserve_reservations_frame x s bs tx msg fence first eq_refl) Mode0))as Query.
change(separated_block_account_key bs target \/created_key s bs tx msg fence first target)in Query.
assert(ModeKey:(created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qi5.lookup_key s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(key_facts_of_lookup s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT & item & address & inner & _ & _ & _ & _ & Rows & Sep).
refine(history_write_rows input ctxt s0 k lower s z bs pl rows n bo arr tx log builder msg fence first first address inner target kb v X sys
D Sys (reached_trans _ _ _ _ _ _ Path Visit) U Pair Rows RT _ Room Low B L Addr Key ModeKey Run Time).
intros q I b n0 d size R;exact(Sep q I b n0 d size (or_introl R)).
Qed.
End Qbrf.

Module QbBj.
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
Import QkM Qas QT Qqq QsY Qaq QkO QaE Qef QQ Qa6 Qab Qan QJ Qbdr Qrl QUO Qb6o QN Qa7 Qaz Qbv.
Import QWC Qbah.
Import QbN0 Qam Qar QaH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_warm_site (h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall base len watch,X base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory z watch=memory x watch.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(store_operand x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre)as Init.
destruct Init as(RT & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(history_warm_storage e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
ltac:(lia) Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L Order RM Run X RT)as Pass.
intros base len watch Own High Cell.
exact(proj2 Pass base len watch Own I ltac:(lia) Cell).
Qed.
End QbBj.

Module QbxC.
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
Import QaGB Qa5D Qvb Qbe3 QayE QaOk QaDS QaO6 QaDQ QE7 Qas QT Qcm Qaq QaE Qa4 QH6 QQ Qa6 Qan QJ Qrl QUO QN Qa7 Qaz Qbv Qae.
Import QWC Qbah.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_store_flow (h t:state 64 HostMemory.HostMemory) ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r watch:
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory x watch=memory h watch in
w2n watch+8<=scratchStart ->w2n log<=w2n watch ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t.
Proof.
intros I Below Upper M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(sstore_flow h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op (Pre & Same).
split;[exact(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
exact(eq_trans(proj2(proj2(proj2 Op))watch Below)Same).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as(Pre & Motion).
destruct Pre as(RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(cache_slot_below_block x ws bs item (proj1 Prefix) Place)as(_ & Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
2:{ transitivity(memory x watch);[|exact Motion].
destruct Eff as[S|[Early|Block]].
- apply S;intro Bad;pose proof(stack_cells_high ev watch Fr Bad);change(w2n watch+8<=w2n heap_limit)in Below;lia.
- apply Early;right;lia.
- apply Block;right;lia. }
destruct Eff as[S|W].
+ refine(store_operand x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj G(conj D(conj B _))) (conj RT _)).
* intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);change(w2n a+8<=w2n heap_limit)in EndA;lia.
* exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+ destruct(readable_storage_buffer_records_keep x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B (or_intror W))as(_ & _ & _ & _ & Post).

split.
* refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
* exists item,address,inner;refine(conj (conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++ exact(evm_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner kb
K88 ltac:(lia) Before After G D B Early Rows).
++ exact(key_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner
(proj1 Order) Gap After G D B Block Rows).
Qed.
End QbxC.

Module QbBk.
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
Import Qik Q1I Qvb QaAh QFl Qas QT Qah QU QaT Qaq QaE Qa4 Qa3l QQ QbO QaN Qct QJ Qac Qag Qrl Qlp QmC Qqy QN QEg QaF.
Import QWC QkM Qbah.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_store_return (s t:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X watch:
let builder:=BuilderKeyBuffer buf in
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory x watch=memory s watch in
w2n watch+8<=scratchStart ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall h y r,reached frame_dispatch_call s (function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
(forall ret,r=Some(panSem.Return ret) ->state_frame t=state_frame y) ->
I y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros builder I Below Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=dispatch_entry s(n2w 85)).
pose proof(reached_dispatch_entry frame_dispatch_call s s t _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\finish_or_error r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
assert(Found:exists y,state_frame z=state_frame y /\I y /\startup_stack y ev rec).
{ assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv & R & -> & _)|(exn & hd & R & _)].
+ exact Fin.
+ fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(handler_exception_gen frame_dispatch_call s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl (fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y & SF & ((RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep) & Same) & Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y /\be x=be y /\
(forall name,List.In name catalog_opcode_keys ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\
(forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,dispatch_return_frame u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write (Dom & Byte & Keys & Words).
assert(Data:memaddrs v=memaddrs u /\be v=be u /\
(forall name,List.In name catalog_opcode_keys ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_ & D & B & K & _)];[|exact(conj D(conj B K))].
split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]].
intros;now rewrite(f_equal (@globals 64 _) E:globals v=globals u). }
destruct Data as(D & B & K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(rows_dispatch_call bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;
split;[exact(rows_frame_step y z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner Before After SF Rows)|];
split;[refine(Keep y z (or_introl SF) _ _);[intros;now rewrite(f_equal (@memory 64 _) SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|
exact(startup_stack_data y z ev rec (f_equal (@memory_globals _) SF) Stack)]) Call)
as(Next & (Dm & Byte & Keys & Words) & _).
now rewrite(Words watch Below).
Qed.
End QbBk.

Module QblS.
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
Import Qaw Qmi QlA QRH QFM QhY Qvb Qabi QiY Qc1 Qim QaJ4 QFl QakA QLQ QjU Qas QY QT QBA QajR Qh3 Qiy Qap Qyb QaT Qaq QaK Qcq Qak Qtm QSC QaE Qlo QuN Qef QQ QcP Qab QxZ Qai Qan QJ QhL Qac Qag QbbQ Qkf Qbxs QLx QavD QaRT QaLt QpP QacE Qrl QbtQ QUO Qbos Qbxt Qbxu QbEN Qbq3 Qbq4 QavY Qhf Qaa QaH QaQ QN Qa7 QG Qaz Qbv QvH QaJ Qdp.
Import QWC Qbxv.
Import Q3P QbxB Qbrf QbBj QbxC QbBk Qv8 Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_store_dispatch_region input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames (sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->store_memory lower s ev rec ->placed_frame_buffer s ev ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b /\w2n b+len<=w2n first))) ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
forall base len watch,sel base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends Sponge Regions base len watch Own High CellW.
pose proof X as(St & (Act & _) & Place).
pose proof(store_sites_warm input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart) in Lim.

destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(Order & ws & item & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(history_store_bundle_region s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia) Cache)as Init.
assert(Below:w2n watch+8<=scratchStart)by(pose proof(Ends base len Own);unfold contained_word in CellW;lia).
assert(Above:w2n log<=w2n watch)by(unfold contained_word in CellW;lia).
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & Name & _).
refine(history_store_return s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel watch Below
Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Before After Name _ Run).
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).

assert(Start:store_scratch s ev rec l z).
{ refine(store_scratch_body s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia) ltac:(lia) All (Frames h At E) _ Body Flow ltac:(lia)).
split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l (f_equal (@memory_globals _) E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _ (f_equal (@memory_globals _) E) Cell). }

assert(Writers:forall site args x body ls rt v y,
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(setter_epilogue h x y z site args body ls rt v r (proj1 Mh) Body Flow Lex Here En Writer)
as(ret & u & fin & Result & U0 & Cu & Ep & Z).
refine(setter_tables_back y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep
(eq_trans(Returned ret Result)Z) _ _ Regions).
- unfold active_child;rewrite <-(f_equal (@globals 64 _) Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(executing_stack_floor s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\memory z watch=memory h watch).
{ split;[exact(proj1 Post)|exact(eq_trans(proj2 Post)(f_equal(fun x=>memory x watch)E))]. }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(history_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws sel lower r watch Below Above
Mh Ev Fr K ltac:(lia) Space ltac:(lia) Order Before Buffer After
(fun site x Lex=>All site x (lreach_reached _ _ _ _ Lex))
_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here (Pre & Prior) En RunY EndY.
set(BundleY:=store_bundle y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
assert(Still:BundleY /\ (forall origin,cache_motion origin x ->cache_motion origin y) ->
memory y watch=memory x watch ->BundleY /\memory y watch=memory h watch).
{ intros(R & _) Eq;exact(conj R(eq_trans Eq Prior)). }
assert(ReadStep:BundleY /\cache_motion x y /\
(forall ptr width a,sel ptr width ->w2n(block_key_address bs)+64<=w2n ptr ->contained_word ptr width a ->
memory y a=memory x a) ->BundleY /\memory y watch=memory h watch).
{ intros(R & _ & Keep);exact(conj R(eq_trans(Keep base len watch Own ltac:(lia) CellW)Prior)). }
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Lh.
pose proof(cache_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- refine(Still (store_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch Before Buffer After Lex Here Pre En RunY) _).
exact(history_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch Before Buffer After Lex Here Pre En RunY base len watch Own High CellW).
- pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,gas_cell h p i=gas_cell s p i)
by(intros p i;change(gas_cell(state_frame h)p i=gas_cell s p i);now rewrite E).
destruct(store_original_layout h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia) Space Order (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Lex Here En)
as(-> & _ & _ & Ready & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
apply ReadStep;refine(history_store_read (function_body guestFn_get_storage_original) input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
(or_introl eq_refl) RunY _ _).
+ rewrite Run;exact Time.
+ exact(store_operand x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
- pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,gas_cell h p i=gas_cell s p i)
by(intros p i;change(gas_cell(state_frame h)p i=gas_cell s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:store_source s bs pl rows n bo arr tx log builder msg fence first Gd /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it (proj1 Cache)(proj1 C0))as(_ & ->).
pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _ & _ & _ & _ & J & _) & _).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz (or_intror(or_intror Part)))]. }
assert(L0:remaining_links h tx).
{ apply(proj2(call_records_frame s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
split;apply Marks;cbn;tauto. }
assert(Initial:separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it (proj1 Cache)(proj1 C0))as(_ & ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split.
+ exact(rows_frame_step s h bs pl rows n bo arr tx first log kb address builder msg fence first (w2n tx) inner Before After E
(storage_buffer_rows s bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first (w2n tx) inner ltac:(lia) Rows)).
+ intros q I p width c sz Part;exact(Sep q I p width c sz (or_intror(or_intror Part))). }
assert(Tracked:tracked_setter h bs pl rows n bo arr tx log builder msg fence first kb (h,addr,Gd)).
{ split.
- split;[exact(read_indexes_state_frame s h bs tx E (proj2(proj2 Ix)))|].
destruct Initial as(_ & prior & a & lo & inner & OK & Rows & _).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(preserve_reservations_frame h h bs tx msg fence first eq_refl)|].
destruct(readable_target_frame bs tx msg fence first s h ev E Target)
as(p & value & Pm & Cm & KeyAt & _).
rewrite Gas,Ptr in Pm;injection Pm as <-.
rewrite Gas,Cell in Cm;injection Cm as <-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:active_warm_driver bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(executing_stack_floor s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:live_lookup_core s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site (proj1(proj1 St)) Warm Core Links Target U Pair Cut Ms (proj2 Source) (proj1 Source) h At E kb cm addr K
(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,addr,Gd)).
{
refine(setter_prefix h z ev bs pl rows n bo arr tx log builder msg fence first kb (h,addr,Gd) lower r site x args
Mh Ev Fr K ltac:(lia) Space ltac:(lia) Order Buffer After (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
_ Tracked Body ltac:(lia) Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0) Tx). }
refine(Still (store_write_site input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia) Mh Fr Ev K ltac:(lia) Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After Track RunY EndY (Writers site args x body ls rt v y Lex Here En RunY) Pre) _).
exact(history_write_site input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia) Mh Fr Ev K ltac:(lia) Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After Track RunY EndY Pre base len watch Own High CellW). }
destruct(current_from_tracked input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Buffer Initial Tracked Lex Here En)
as(-> & Arg & Rem & Ready).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
apply ReadStep;refine(history_store_read read_storage_body input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
(or_intror(conj eq_refl(conj Buffer(conj Rem (All site x (lreach_reached _ _ _ _ Lex)))))) RunY Cut _).
exact(store_operand x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
}
split;[|reflexivity].
refine(store_operand s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal (@globals 64 _) E)|split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]]].
intros;now rewrite(f_equal (@memory 64 _) E:memory h=memory s).
Qed.

Theorem history_store_dispatch input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames (sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->store_memory lower s ev rec ->placed_frame_buffer s ev ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
forall base len watch,sel base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends.
exact(history_store_dispatch_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel D
Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean (fun b len W=>or_introl(Ends b len W))).
Qed.
End QblS.

Module Qbjr.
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
Import QjH QgU QU Qd5 Qde Q4g Qpj Qbf QQ QJ Qii QaUZ Qr1 QpP QBT QN Qam Qar Qad Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Finish.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words (a b:state 64 F) frames:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
(forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->memory b p=memory ep p) ->
(forall base len,sel base len ->24<=len) ->
covered_reads dir (w2n arr+128) (w2n tx) sel a ->
exists hp parts records zones index,heap_ptr_at a hp /\w2n hp<=w2n heap_limit /\
history_frozen a dir (w2n tx) parts records zones index /\
(forall base len,(sel base len /\w2n arr+128<=w2n base /\w2n base+len<=w2n tx) ->
forall p,contained_word base len p ->memory b p=memory a p).
Proof.
intros M Links Bounds Storage Done Run Child Sizes (hp & parts & records & zones & index & H & Frozen & Span).
pose proof Storage as((ws & item & _ & _ & _ & Tables) & _).
destruct(finish_branches_root a b Done Run)as(ep & _ & Epi & Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _ (conj Frozen _))).
- destruct Tables as(h & _ & _ & _ & Q & _ & Max & _).
unfold heap_ptr_at in Q;rewrite H in Q;injection Q as <-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick & Low & High).
transitivity(memory ep p).
+ destruct Exit as[(_ & Root)|(Kind & Path & Arm)].
* now rewrite(root_restore_memory _ _ Root).
* exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+ exact(history_epilogue_words a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi base len ltac:(lia) (Sizes base len Pick) High p Cell).
Qed.
End Finish.
End Qbjr.

Module Qag0.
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
Import Qm9 Qit QmQ QsA Qas QU Qd5 Qde Qdm Qiy QaT Qbf QbF Qdl QaK QAR QbA QaR QcQ QxZ Qai Qer QFz Qct QJ Qac Qag QaMc Qii Qr1 QadD QtJ QoC QmD QtK Qdw Qhg Qaa QN Qam Qar QG QbD Qad Qdp Qae.
Import Qtm Qaz.
Import QBa BBCopy Qcq.
Import QblR Qv8 QpP.
Import QblS QvH QiY QMx Qqa Qrz Qaw QaQ QaE QLx Qags Qak Qim.
Import Qbjr QgU QjH Qpj Qab QQ.
Import Qaq Q6Z Qnh.
Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Definition history_other_dispatch (s:state 64 HostMemory.HostMemory) lower:=
(forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->w2n op<>71 ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->w2n op<>84 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->
w2n op<>85 ->Keep a b).

Definition history_after_account (s:state 64 HostMemory.HostMemory) lower:=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->Limit a ->
forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->memory b p=memory ep p) /\
history_other_dispatch s lower.

Theorem history_account_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->payment_light_sites start (lower+1) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len /\w2n c+len<=w2n tx) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall a,payment_origin L head a (lower+1) ->cache_clear_of sel a) ->
history_after_account head lower ->
history_after_self bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub CodeStart Fuel Lights Heads Incl Sizes Stored ClearCache (Fin & Sites).
split.
{ intros a b At Done Run Time Origin Live Next LimitA.
assert(Here:payment_origin L head a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a Here)as(frames & Storage).
exact(history_finish_words bs pl rows n bo arr tx log buf msg fence first dir floor sel a b frames
(path_mapped _ _ _ _ (conj CodeStart (Qak.declaration_domain _ _ _ D)) (reached_trans _ _ _ _ _ _ Root At))
(proj2(proj1 Live)) Bounds Storage Done Run (Fin a b At Done Run Time Origin Live Next LimitA)
(fun p len S=>proj1(Sizes p len S)) LimitA). }
destruct Bounds as(_ & JL & BO & _).
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
assert(Cases:((((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84) \/
(w2n op=85 /\forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->store_memory (lower+1) a ev rec)) \/ Keep a b).
{ destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84))as[Kind|Else];[left;now left|].
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
- left;right;split;[exact Yes|].
destruct Lights as(_ & _ & _ & _ & _ & Ready & _).
exact(history_dispatch_ready start head a b L lower op 85 _ Root
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Ready Edge0 At Fetch No Writer E Yes).
- right;exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self
ltac:(tauto) ltac:(tauto) ltac:(tauto) ltac:(tauto) ltac:(tauto) Operands Diff No85). }
destruct Cases as[Kind|Done];[|exact Done].
pose proof(ClearCache a Origin)as Away.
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
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->copy_ready a).
{ intro Code;exact(proj1(payment_dispatch_ranges start a pre CodeStart
(reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_introl Code))))). }
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
destruct Bound as(hp & parts & records & zones & index & H & Frozen & Span).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own & Lo & Hi).
pose proof WordIn as(Low & High);change(w2n heap_limit)with scratchStart in Max.
destruct Kind as[Kind|(Byte85 & Memory)].
2:{ rewrite Byte85 in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
refine(history_store_dispatch input ctxt s0 k (lower+1) a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) _ _ (proj2(proj1 Live))
(readable_target_frame bs tx msg fence first pre a ev Eq Target) ltac:(lia) (Memory ev rec Entry Fr Space) BufA Bl _ End Storage
(runtime_subset a bs tx msg fence first sel owns R Incl) Away (fun p len0 Q=>proj2(Sizes p len0 Q)) Sponge
(runtime_subset b bs tx msg fence first _ owns (proj1(proj1(proj1 Next))) Sub)
c len addr Own ltac:(lia) WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(dispatch_key_gap input ctxt s0 k a bs tx log D (conj CodeStart (Qak.declaration_domain _ _ _ D))
(reached_trans _ _ _ _ _ _ Root At) Bs Ts Jname Fit). }
destruct Kind as[Kind|Byte].
2:{ rewrite Byte in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Owner & _).
exact(history_sload input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first tail l aa ak
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) U P ltac:(lia) BufA Owner sel Away Sizes
owns R c len addr (Incl c len Own) Own ltac:(lia) WordIn). }
refine(history_account_cell input ctxt s0 k a b (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Kind Copy BufA (reached_trans _ _ _ _ _ _ Root At) U P Sponge Nest Xa Res Handles (proj2 Links) Fetch E ltac:(lia) Order addr ltac:(lia) ltac:(lia) _).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qag0.

Module Qcqr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qacz Qaw Qas QU Q1n Q8n Qbn Qap Qak QQ Qab Qai QcT Qaf QJ QrJ QRM Qdw Qapn Qaa QN Qam QG QadI QdJ Qe4 Qfk.
Import Qbk Qad Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Section ReadLinks.
Variable deploy:prog 64.

Theorem history_heap_read_words (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch deploy).
{ split.
- exact(creation_read_setters deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(Bounds a W)as L.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet (w2n stop-w2n packet) ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Updates as(Sets & Wit).
enough(Both: Q mid /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Included _ _ (or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.Qapn.pre_getter_checked])
Q mid val _ _ _ Me Run Time _ Init (fun _ _=>eq_refl)).
- intros s t hp top R Fr Prev a W.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as <-.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
rewrite(table_older_words _ _ _ _ Fr a ltac:(lia));exact(Prev a W).
- intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R Prev a W.
exact(eq_trans(proj2(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R) a W)(Prev a W)).
- intros body x z v Kind At Ev Cut R Prev a W.
exact(eq_trans(proj2(Wit body x z v Kind At Ev Cut R) a W)(Prev a W)).
- split.
+ intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R.
split;[exact(proj1(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R))|contradiction].
+ intros body x z v Kind At Ev Cut R.
split;[exact(proj1(Wit body x z v Kind At Ev Cut R))|contradiction].
Qed.
End ReadLinks.
End Qcqr.

Module QabQ.
Import QrJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qit Qas QT QU Qd5 Qbn Qhx Qap Qak QQ Qcz Qab Qai QaIL QcT QJ QaY QP7 QQR Qa0Y Qwm QUP QaDZ Qdw Qhg QaBb QgP Qapn Qaa QDT QG Qad QaS QdJ Qdp Qae.
Import Qxf QW4 QW0 Qaz.
Import Qlf.
Open Scope N_scope.

Import alignment.
Import QZ QY.

Import Qb6y QcfF Q35 Qcqr Qam QN.
Local Opaque evaluate guest_table guestAst.

Theorem history_update_accounts input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall region size watch,owns region size ->contained_word region size watch ->
w2n arr+128<=w2n region ->
history_code_accounts root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low.
intros wide More body x out v key Kind Get Name Query (R & Prev) Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To) Name Query Sub Room Names Geo watch (or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low))))) _ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0 & Out & Sub0).
destruct(output_storage_key_binding input ctxt s0 k out0 _ u D Out (reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached root entry _ u log (proj1 M) Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU) Sub Room Ju Geo Buf0 KeyEnd watch (or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low))))) Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:under_output start (function_body guestFn_get_account)x).
{ destruct Packet as(out0 & Out & Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia) Room Sub (ex_intro _ key(conj Name Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) x lower bs tx msg fence first wide key (path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R Prev).
- pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & TF & FM & _).
destruct(history_heap_read_words _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v (fun a=>a=watch)
D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub (ex_intro _ key(conj Name Query))
ltac:(intros q ->;destruct Cell;lia) ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell]) R)as(_ & Keep).
exact(Keep watch eq_refl).
Qed.
End QabQ.

Module Qdzt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qby QT QaW QU Qmc Qaq Qa1 QbT QQ QZr Qaf QJ QsQ Qac Qbx QN QDT Qad Qau Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Theorem protected_code_hash {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qac.state_frame t=Qac.state_frame fin.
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
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (@preserves_key_sound F k 6)deposit_hash_statement (All k K) c u None (path_code _ _ (proj1 M)_ _ At) Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,(Keys _ (or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.
End Qdzt.

Module Qdzu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import lemmas.
Import extra.
Import QY QT Qay2 QYb QaW QU QZ Qaq Qcj Ql5 QQ Qab QaFx QbQ Qaf QJ QsQ Qac Qbx Qaa QN QaEq QDT Qad Qbk Qata Qau Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem protected_code_account {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(ProofBatch0088.Qay2.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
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
pose proof copy_names as All;rewrite forallb_forall in All;exact(full_globals_sound key _ (preserves_key_sound key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import extra.
Import Parameters.
 
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem protected_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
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
(Transfer s x _ _ M Fm ltac:(intros k L;apply G;cbn in L;intuition congruence)(fun a0 A0=>Hi a0 ltac:(lia)) Ps) Ev). }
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
destruct(protected_code_account c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back & Hi).
eapply(Same fin);[exact(mapped_preserved _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame Keys Hi Pc) Exec).
Qed.
End UpdatesHigh.
End Qdzu.

Module QbBl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qit QcyH Qas QT QU Qd5 Qbn Qhx QQ Qab QcT QJ QaY Qazk Qdzu Qwm QUP QaDZ Qdw Qhg Qhq Qaa QaQ QN QDT Qad QaS Qdp Qae.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate guest_table guestAst.

Lemma history_order_step {F}(x y:state 64 F) w:history_keys x y ->history_order x w ->history_order y w.
Proof.
intros Keys (fp & sp & Fp & Sp & Rest);exists fp,sp;split;[rewrite Keys;[exact Fp|cbn;tauto]|].
split;[rewrite Keys;[exact Sp|cbn;tauto]|exact Rest].
Qed.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition history_high_sites (watch:word 64):=
forall call site fin hp ptr len value,
reached root entry (function_body guestFn_set_code)call ->
(exists key,has_word call(strlit "addr")key /\owned_query 20 owns key) ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hp ->has_word site(strlit "h")hp ->aligned 3 hp ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hp(n2w 32)in
w2n hp+32<=w2n top ->heap_ptr_at site top ->
evaluate(set_code_updates,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(add_interval owns hp top) ->caller_table_links site ->
history_order site watch ->history_keys site fin /\memory fin watch=memory site watch.

End Hash.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\caller_table_links s).

Lemma history_updates_high:
mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->w2n msg+176<=w2n packet ->
scratchStart<=w2n watch ->
history_protected_accounts root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
history_high_sites root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room High Accounts.
intros call site fin hash ptr len value At (key & Address & OwnedKey) Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links Order.
set(wide:=add_interval owns hash top).
set(reg:=fun st:state 64 F=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x /\caller_table_links x) /\history_keys site x /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:has_word site(strlit "addr")key)by(unfold has_word;rewrite Addr;exact Address).
refine(proj2(protected_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj (conj Init Links) (conj (fun _ _=>eq_refl) eq_refl)))).
- intros x y My E ((R & W) & K0 & Prev);split;[|split;[intros k I;rewrite (f_equal globals E:globals y=globals x);exact(K0 k I)|now rewrite (f_equal memory E:memory y=memory x)]];split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W).
- intros x ((((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys Hi ((R & W) & K0 & Prev);split.
2:{ split;[intros k I;rewrite Keys;[exact(K0 k I)|right;right;exact I]|now rewrite Hi]. }
split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(payment_runtime_frame x y bs tx msg fence first wide hp next (proj1 R) Frame W).
- intros x out v tab desc Visit Tab Key Val Slot ((R & Prev) & K0 & Word0) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
destruct(payment_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) Q Tab Key Val R Run Prev)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
split.
+ intros k I;rewrite (commit_journal_keys _ x out v (or_intror eq_refl) (proj1(path_mapped _ _ _ _ M To)) Run k I);exact(K0 k I).
+ pose proof(runtime_tables_with_packet x bs pl rows count bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction x bs tx msg fence first wide _ (fun b n B=>or_introl(Base b n B)) (proj1 R)))as Layout.
destruct Geo as(Lo & Hi & Arr & Tx & _).
exact(eq_trans(tx_jset_high root entry x out bs pl rows count bo arr tx log (BuilderKeyBuffer buf) msg fence first
code_row_spec tab hash v desc M Layout Lo ltac:(lia) (proj1 Names)(proj2 Names)
ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto) Slot Tab Key Val To Run watch High)Word0).
- intros body x out v Kind Visit K (R & K0 & Word0) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide (fun b n O=>or_introl O) body x out v key Kind
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia) (history_order_step site x watch K0 Order))as(New & Keys & Keep).
exact(conj New(conj (fun k I=>eq_trans(Keys k I)(K0 k I))(eq_trans Keep Word0))).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Updates.
End QbBl.

Module QbER.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU Qbn Qhx Qap QQ Qab QcT QJ QaY QVY Qazk Qdzt QbBl Qq7 Qdw QbYx Qaa QG Qdp Qae.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Theorem history_hash_high start (watch:word 64):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
scratchStart<=w2n watch ->history_high_sites root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
forall call fin ptr len value,reached root entry (function_body guestFn_set_code)call ->
(exists key,has_word call(strlit "addr")key /\owned_query 20 owns key) ->
has_word call(strlit "code")ptr ->has_word call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns /\caller_table_links call ->history_order call watch ->history_keys call fin /\memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut (Init & Links) Order.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & Fm & Mf & TopFit & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(protected_code_hash call fin hp len _ _ _ value Mc Ptr Max Len (reached_set_code_workspace start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=heap_next hp(n2w 32))in *.
assert(Group:reg site(add_interval owns hp top)).
{ refine(reserve_hashed_buffer call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n sponge_frontier) Mc Init Prefix Ptr H (aligned_heap_next _ _) ltac:(lia) Room Bfloor Floor Ifloor _ Dom Byte (fun a A B=>Mem a A (or_introl B)));intros k K;apply Keys;cbn[List.In] in K |- *;tauto. }
assert(Cut':lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:caller_table_links site).
{ refine(payment_links_window call site bs tx msg fence first hp top owns hp 0 (w2n sponge_frontier)
(proj1 Init) Ptr H ltac:(lia) ltac:(left;lia) (or_intror eq_refl) _ _ Dom Byte Bfloor (or_intror Prefix) _ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound (or_introl High)). }
assert(Ks:history_keys call site)by(intros k I;apply Keys;right;right;right;right;exact I).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold has_word;rewrite Names by discriminate;exact Code) Size (Names (strlit "addr") ltac:(discriminate) ltac:(discriminate))
Small Range (proj1 Room) H Exec Cut' Group L (history_order_step _ _ _ Ks Order))as(Kf & Keep).
split.
- intros k I;rewrite(f_equal globals Last:globals fin=globals last);exact(eq_trans(Kf k I)(Ks k I)).
- rewrite (f_equal memory Last:memory fin=memory last),Keep.
destruct Room as(R1 & R2);change(w2n heap_limit<=w2n watch)in Low.
apply Mem;[|right;lia].
assert(w2n sponge_frontier<=w2n heap_limit)by(apply N.leb_le;vm_compute;reflexivity);lia.
Qed.
End Hash.
End QbER.

Module Q9x.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQQ Qd5 Qav Qbn Qap Qak QQ Qai QcT QJ QHy Qa7m Qa0Y QrJ QN QG Qaz QdJ.
Import QRP QabQ Q35 QaHd QaLF Qdw QaQ Qam QU Qc1 Qhq.
Import QT Qdp.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import panProps.

Import QbER QbBl Qazk.
Local Opaque evaluate guest_table guestAst.

Theorem history_publication_high input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->
journal_code root ->under_output start root en ->
reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->
forall x y hp len rv,reached root en(function_body guestFn_set_code)x ->
payment_code_target bs tx msg fence first x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->
registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->
caller_table_links x ->
forall watch,scratchStart<=w2n watch ->history_order x watch ->
history_keys x y /\memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room
x fin hp len v Path (key & region & Address & Tgt & Size & Cover) Code Len Small Range Exec Cut (Rx & Catalog) Prev watch High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(combine_runtime_regions x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
refine(history_hash_high root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start watch M (Qav.declaration_base _ _ _ D) Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) High _
x fin hp len v Path (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables Catalog)Prev) Order).
refine(history_updates_high root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch
Me Broad Geo Names Stable Room High _).
exact(history_accounts_high input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Broad KeyEnd Geo Names Stable Origin Root Room watch High).
Qed.
End Q9x.

Module Qaam.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQQ Qd5 Qav Qbn Qap Qak QQ Qai QcT QJ QHy Qa7m Qa0Y QrJ QN QG Qaz QdJ.
Import QRP QabQ Q35 QaHd QaLF Qdw QaQ Qam QU Qc1 Qhq.
Import QT Qdp.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Theorem history_publication_heap input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->
journal_code root ->under_output start root en ->
reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->
forall x y hp len rv,reached root en(function_body guestFn_set_code)x ->
payment_code_target bs tx msg fence first x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->
registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->
caller_table_links x ->
preserves_reservations x y bs tx msg fence first /\
forall more,runtime_tables_owning x bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->contained_word b l watch ->
memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (Rx & Catalog) Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;intros more Tgt;set(wide:=fun b size=>protected b size \/more b size);
pose proof(combine_runtime_regions x bs tx msg fence first protected more Rx Tgt)as Tables;
assert(Sub:forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->wide b size)
by(intros b size O;left;exact(Protect b size O)).
- pose proof(payment_code_publications input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Sub KeyEnd Geo Names Stable Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (conj(conj Tables Catalog)Prev))as((Post & _) & _).
exact(runtime_table_restriction y bs tx msg fence first wide more (fun _ _ O=>or_intror O) Post).
- intros b l watch O Low Cell.
refine(history_set_code_word start en lower root bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch
M (Qav.declaration_base _ _ _ D) Root ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(destruct Cell;lia) (ex_intro _ b(ex_intro _ l(conj(or_intror O)Cell))) Sub _
x y hp len rv At Target Code Len Small Range Exec Cut (conj(conj Tables Catalog)Prev)).
intros expanded Next.
refine(history_code_updates root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded watch
Me (fun q size H=>Next q size(Sub q size H)) Geo Names Stable Room b l (Next _ _ (or_intror O)) Low Cell _).
exact(history_update_accounts input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded
D U P Nib Sponge Bl Arr Floor (fun q size H=>Next q size(Sub q size H)) KeyEnd Geo Names Stable Origin Root Room
b l watch (Next _ _ (or_intror O)) Cell Low).
Qed.
End Qaam.

Module QbN1.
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
Import QkF Qcx QkM QhY Qalp Qim QE7 Qas Qv6 QpJ Qyb QaE QbL Qkf QZF QnH QpP QacE Qhf QaQ Qam Qar.
Import Qrl Qv8 QQQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem history_chain_bundle_region (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb (sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (b=msg /\len=176))) ->
reserved_chain s bs tx msg fence first frames ->w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (fun b len=>sel b len \/chain_regions s frames b len).
Proof.
intros builder ((w0 & i0 & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
(owns & Own & Full) RT Clean Ends Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
set(X:=fun b len=>(sel b len \/chain_regions s frames b len) \/cache_regions ws item b len).
assert(Clear:forall q,List.In q inner ->apart_from X q).
{ intros q I.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[[Selected|W]|Curr].
{ destruct(Ends b len Selected)as[Old|[-> ->]].
2:{ pose proof(proj2(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)
fence (w2n first-w2n fence) d size (or_introl(or_intror(conj eq_refl eq_refl))) Seg)as Sep.
pose proof Lay as(_ & _ & _ & _ & _ & Fm & Size & _).
unfold segment_apart in *;lia. }
left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
{ exact(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size (or_introl(conj Res W)) Seg). }
destruct(N.lt_ge_cases lo (w2n b+len))as[Large|Small].
- apply(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+ pose proof(cache_slot_below_block s ws bs item Cache Place);lia.
+ right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
assert(Base:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner).
{ destruct Prev as(pr & Data & Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low (Floor p RegP))]. }
split.
- refine(combine_runtime_regions s bs tx msg fence first sel (chain_regions s frames) RT _).
refine(runtime_subset s bs tx msg fence first _ _ Own _).
intros b len (p & r & I & Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len [Selected|(p & r & I & Rel)] c k Seg.
{ exact(Clean ws item Cache b len Selected c k Seg). }
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+ exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+ right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.

Theorem history_chain_bundle (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb (sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->
reserved_chain s bs tx msg fence first frames ->w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (fun b len=>sel b len \/chain_regions s frames b len).
Proof.
intros builder Head Own RT Clean Ends.
exact(history_chain_bundle_region s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel
Head Own RT Clean (fun b len W=>or_introl(Ends b len W))).
Qed.
End QbN1.

Module QbES.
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
Import Qacl QVW QT Qah QU QMg Qee Qcm QaT QbM Qaq QaK Qa4 QQ QbO Qab QaN Qct Qan QJ QaY Qac Qlp QmC QN QEg QanQ Qa7 QaF.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section History.
Context {F:Type}(s:state 64 F)(watch:word 64)(P:state 64 F->Prop).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Below:w2n watch+8<=scratchStart.
Hypothesis Transfer:forall x y,operand_heap x y ->P x ->P y.
Let Step:=fun x=>P x /\memory x watch=memory s watch.
Lemma watch_move x y:operand_heap x y ->Step x ->Step y.
Proof.
intros A (I & W);split;[exact(Transfer x y A I)|].
exact(eq_trans(proj2(proj2(proj2 A)) watch Below)W).
Qed.
Lemma watch_same (x y:state 64 F):state_frame y=state_frame x ->Step x ->Step y.
Proof.
intros Eq;apply watch_move;apply(operand_heap_frame x x y Eq);repeat split;intros;reflexivity.
Qed.
Definition history_destruction_writers main (start:state 64 F) lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.

Theorem history_destruction_return main (start t:state 64 F) lower ev rec:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->Step s ->history_destruction_writers main start lower ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
refine(destruct_flow h y ev Step r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z _;exact(watch_move x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(watch_same s h Eq Seed). }
set(op:=255)in Fetch.
assert(Kind:List.In op simple2_ops)by(right;now left).
set(Q:=fun y:state 64 F=>Step y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(watch_same x y SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code s);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(proj2 Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
rewrite(f_equal (@memory 64 _) Fin:memory t=memory last).
exact(eq_trans(Words watch ltac:(lia))(proj2 Qz)).
Qed.
End History.
End QbES.

Module ReceiptHistoryRelocationStep.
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
Import QE8 QnR Qxu Qac Qag QaQ Qam Qbk.
Import QatA QaE Qaz.
Open Scope N_scope.

 
Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first :=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
runtime_tables_owning y bs tx msg fence first owns /\
forall b len,owns b len ->(w2n log+journal_bytes<=w2n b /\w2n(block_key_address bs)+64<=w2n b) ->
forall p,contained_word b len p ->memory y p=memory x p.

Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(owning_data_same x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first (f_equal (@memory_globals _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)).
Qed.

Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:
history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->
history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx & X);destruct(B owns Rx)as(Ry & Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.

Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first :=
covered_step s t tx msg /\history_relocation_step log s t bs tx msg fence first.

Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(covered_data s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.

Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:
history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C & R)(E & S);exact(conj(covered_trans s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End ReceiptHistoryRelocationStep.

Module Qcqs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qaw Qfy Qbl QatA QbkV QLQ QY QT Qbwx QaKE Qani QU Qax QcS QbcQ QQ Qa6 QcO QeT Qab QeM QNU Qaf Qan QaqN QJ QbeQ QhL Qag QbL QaH QMq QN Qam Qar Qaz Qbv QaJ Qpt Qad QaX Qgo Qao Qxt QaS Qwx Qb2.
Import QxP Qc1 Qhq Qavw QJI Qg0.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](QcO.callees clear_storage).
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

Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->remaining_links s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.

Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
covered_step en caller tx msg /\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg /\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Cov & Rel);split.
- exact(covered_trans en s t tx msg Cov (covered_data s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel (history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(covered_data en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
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
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key (n2w 1) ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query (path_mapped _ _ _ _ Map Entered) T K V Run)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0 (or_intror I) W). }
exact(covered_set z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key (n2w 1) ret
Tables MemberMark Field Selected Ptr Align Hi Query (path_mapped _ _ _ _ Map Entered) T K V Run (marked_links z tx Links)).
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
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
pose proof(owning_storage_key_frame z t bs tx msg fence first O Group (or_introl Buffer)
(proj1 Order)(proj2 Order) Names Domain Byte Words)as Post.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I (_ & Bound) p0 W;apply Words;right;pose proof(proj2 Order);unfold contained_word in W;lia. }
apply(covered_frame z t tx msg hp hp Ptr Stop (N.le_refl _) Domain Byte (marked_links z tx Links)).
exact(record_frame_owned z t bs pl rows n bo arr tx log builder msg fence first hp (block_key_address bs) 64
Tables Next Ptr Buffer (proj2 Order) Domain Byte Writes).
Qed.
End Qcqs.

Module QVf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qaw QxP Qc1 QY QT Qzy QU QnR QaE Qfx QQ Qg0 QRa QJI Qab Qbd QJ QhL QbL Qhq Q1D Qhr QS9 QaH QCh QMq Qam Qar QaJ Qad Qgo Qxt QaS Qb2 Qae.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.


Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X R RX)as Tables.
assert(J:O log journal_bytes).
{ left;unfold base;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
split.
- apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(reserved_tables_across_journal s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I (L & _) p W.
destruct RX as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_ & _ & End);unfold contained_word in W;apply Write;lia.
Qed.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:table_bytes row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(table_address row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(history_relocation_trans log s z t bs tx msg fence first _ (history_relocation_trans log z last t bs tx msg fence first _
(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+ destruct(owning_supported_set z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) W).
+ destruct(owning_heap_read_set false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) W).
Qed.
End QVf.

Module QcFz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qaw QRy QxP Qc1 QY QT QL9 QaE Qfx QQ Qg0 QRa Qab Qbd QJ QhL QbL Qhq QbeJ QaCr QaH QMq Qar QaJ Qad Qgo Qxt QaS Qb2.
Import ReceiptHistoryRelocationStep QVf.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem history_relocation_jdel {F}(en s t:state 64 F)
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
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:truncate_row z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 32=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first
(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(history_relocation_trans log z last t bs tx msg fence first _ (history_relocation_frame log last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
destruct(reserved_linked_delete z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row (table_address row) value O (fun b len I=>or_introl I)
Group Member Slot M T Eval)as(Post & Saved & _).
+ intros _ h r H Bind ReadyR.
destruct Bind as((_ & Cell) & _ & _).
change(gas_cell z tx 32=Word(table_address r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(reusable_address_unique z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+ split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p (or_intror I) W).
Qed.
End QcFz.

Module ReceiptHistoryCoveredDestroy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaO7 QbDU QatA QY QT QaKE QaE QQ Qa6 QNU QhL Qac Qag QaH Qaz QaTL Qbv QaJ Qgo Qxt QaS Qwx.
Import Qafi QxP Qa67 QRy QaxO.
Import ReceiptHistoryRelocationStep Qcqs QcFz.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Theorem history_covered_destroy_storage {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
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
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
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
refine(history_transfer_trans log en caller t bs tx msg fence first _ (history_transfer_trans log caller z t bs tx msg fence first _
(history_transfer_trans log z last t bs tx msg fence first _ (history_transfer_data log last t bs tx msg fence first (f_equal (@memory_globals F) Exit)
(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit))))).
+ exact(history_clear_prefix_effects en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity)).
+ exact(history_transfer_data log caller z bs tx msg fence first (f_equal (@memory_globals F) Entry)
(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)).
+ exact(conj(covered_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End ReceiptHistoryCoveredDestroy.

Module QcfM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbl QaUM Qbs4 QatA QY QT Qa23 QU QaE QQ Qa6 Qab QNU QJ QhL Qac Qag QdL Qazi QaSC QaH QCh QN Qar Qaz Qbv QaJ Qad Qgo Qxt QaS Qwx.
Import Qafi QxP Qa67 QRy QaxO.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy QVf.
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


Theorem history_covered_modify_commit {F}(en t:state 64 F)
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
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (history_transfer_trans log en u v bs tx msg fence first Cov (history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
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
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(covered_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
(history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End QcfM.

Module ReceiptHistoryCoveredTransfer.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QbIn QatA Qa5K QT QyY Qyj QU QaE QQ Qa6 Qab QJ QhL QaH Qha Qaz Qbv Qgo Qxt QaS Qwx QaG4.
Import Qafi QxP Qa67 QRy QaxO.
Import ReceiptHistoryRelocationStep QcfM.
Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Import Parameters.

Theorem history_covered_account_commit {F}(en t:state 64 F)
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
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(history_covered_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret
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
End ReceiptHistoryCoveredTransfer.

Module QcFA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qaw QaO7 QatA Qjw QbkV QRy QxP Qc1 Qafi QPr QY QT Qzy QyY QU QGo QaE QQ Qg0 QRa Qab Qbd QJ QhL Qag QbL Qhq Qhr QS9 QaH QMq Qar Qke QaJ Qad Qgo Qxt QaS Qb2.
Import ReceiptHistoryRelocationStep QVf.
Open Scope N_scope.
Import panProps.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Theorem history_created_transfer_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
has_word en(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
pose proof(modify_state_commit_journal_key en s ca (proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:preserves_reservations s z bs tx msg fence first).
{ intros X RX;refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(created_key_row z bs tx msg fence first ca account_row stop row
(created_key_keep s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(runtime_resident_set z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as TablesLast.
destruct(setter_layout_globals z last stop rv MapZ Stop Align Hi Eval)as(_ & top & Pt & _ & Le).
refine(covered_trans s z t tx msg _ (covered_trans z last t tx msg _
(covered_data last t tx msg (f_equal (@memory_globals F) End)(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)))).
+ refine(covered_frame s z tx msg hp stop Ptr Stop (proj1 Span) Domain Byte (marked_links s tx Links) _).
exact(record_frame_owned s z bs pl rows n bo arr tx log builder msg fence first hp log journal_bytes
Tables (proj1 Layout) Ptr Own After Domain Byte (fun a Low Outside=>Write a (or_introl Low) ltac:(lia))).
+ destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
refine(covered_frame z last tx msg stop top Stop Pt (proj1 Le) D B
(marked_links z tx (fun spec I=>RowFrame spec I (Links spec I))) _).
exact(record_frame_peer z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv
(proj1 Layout) TablesLast Member ltac:(discriminate) ltac:(discriminate) Slot MapZ Tab Key Value Eval).
}
refine(history_relocation_trans log s z t bs tx msg fence first _ (history_relocation_trans log z last t bs tx msg fence first _
(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key z (table_address row) ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & Keep & _).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) W).
Qed.
End QcFA.

Module Qcqt.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbl QaUM Qbbz Qjw QbAi Qa5O Qa7c Qa5K Qafi QT Qyj QU QaE QQ Qa6 Qab QNU QJ QhL Qac Qag QdL Qazi QaSC QaH QN Qha Qaz Qbv QaJ Qgo Qxt QaS Qwx QaG4.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcFA.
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


Theorem history_created_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->created_key en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (history_transfer_trans log en u v bs tx msg fence first Cov (history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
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
pose proof(created_key_keep en u bs tx msg fence first ca (fun X V=>proj1(proj2 Cov X V)) CK)as Held.
destruct(creation_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_created_transfer_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).


Import Parameters.

Theorem history_readable_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_account_commit_key tx sender \/created_key z bs tx msg fence first sender) ->
(separated_account_commit_key tx recipient \/created_key z bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\history_transfer_step log z t bs tx msg fence first.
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
(separated_account_commit_key tx key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map) Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key & Addr & [Sep|Own]).
- destruct(commit_with_message z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(history_covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact Step.
- destruct(creation_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New & NewIndexes & NewFloor & NewLinks & Keep & High & Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(history_created_modify_commit z t bs pl rows n bo arr tx log builder msg fence first ret key
Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End Qcqt.

Module QcfN.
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
Import QkH Qaw QRO QhL QaBA Qc1 QRz QT QU Qap Qi5 QcP Qxu Qai QJ Qg2 QaHx Qpa Qaa Qbh QaH QaQ QN QG Qbk QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\read_indexes s bs tx) ->
forall X,runtime_tables_owning s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey & BlockKey)].
- assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QaBA.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM (proj2 Ix) Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2 Ix) L)as(Tx & Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _) RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O bs s t).
{ refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl))) _ _ _ _ Run).
- intros u v E (R & A & Fz);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(preserve_reservations_frame u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A & Fz) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad (R & A & Fz) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key (table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) R O A BsR TxR MsgR P88)
as(Post & Own & Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a (Lo & b & len & R & C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.
End QcfN.

Module Qb6G.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qjw Qasf Qavz QcnB QxP Qc1 Qago Qcc6 QT Qyj QU QdM QnR Qap Qak QHp Qq1 QaE QQ QcP Qa6 QeT QaWs Qab Qai QeM Qaf QJ Qc9 Qaa QN Qam Qha QG Qaz Qbv Qbk Qao QaG4 QVx.
Import Qcqt QcfN QaHx QsN QaQ.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem history_transfer_word_region (held:word 64->N->Prop) base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
runtime_tables_owning en bs tx msg fence first held ->held base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->R en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\preserves_reservations en x bs tx msg fence first /\memory x watch=memory en watch).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live(conj(fun _ V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Own & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ split;[intros X V;exact(proj1(relocation_data x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
rewrite(f_equal fst Same:memory y=memory x);exact Word.
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Fields & Links) & Own & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+ split;[intros X V;exact(proj1(relocation_heap x y bs tx msg fence first hp top Frame X(Own X V)))|].
destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & Top & Limit & _).
pose proof(heap_fold x hp h (table_heap_before _ _ _ _ Frame) Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame watch);[exact Word|lia].
- intros site args Here x body ls rt r y At (Tables & Own & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\preserves_reservations z y bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New & Keep & Words).
split;[exact New|split;[exact(preserve_reservations_trans en z y _ _ _ _ _ Oz Keep)|]].

assert(Q:receipt_query z bs tx key).
{ destruct Safe as[Sep|Cr];[now left|right;exact(created_key_reads z bs tx msg fence first key Cr (proj1(proj2 Tz)))]. }
refine(eq_trans (transfer_getter_tracked input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge key Q Addr (conj(proj1 Tz)(proj1(proj2 Tz))) held (Oz held Input) watch _) Word).
split;[unfold contained_word in Cell;lia|exists base,len;auto].
- intros u last rv Seen (Ready & Own & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ Own K)]. }
destruct(history_readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & _ & Keep).
split;[exact New|split].
+ intros X V;exact(proj1(Keep X (Own X V))).
+ exact(eq_trans (proj2(Keep held (Own held Input)) base len Region (conj LogEnd KeyEnd) watch Cell) Word).
Qed.

Theorem history_transfer_word (held:word 64->N->Prop) base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
runtime_tables_owning en bs tx msg fence first held ->held base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n watch+8<=w2n tx ->R en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd.
exact(history_transfer_word_region held base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Input Region Cell LogEnd KeyEnd (or_introl WatchEnd)).
Qed.
End Qb6G.

Module Qcqu.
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
Import Q2U Qpu QacD Q2V QaC9 QaBB QiY Qc1 QjU Qh4 QfE Qas QT Qah QU Qav Qap QaT QaV Qak Qbb Qq1 QaE QKm Qcb Qbr QQ Qa6 Qab Qai Qdc Qaf QxN QJ Qc9 Qac Qan Qag Q9u QazZ QaEy Qaa QN Qha Qa7 QG Qaz Qbv.
Import Qak5.
Import Qb6G Qrl Qcx Qam QaQ Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_placed_word (X:word 64->N->Prop) base len watch input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys move en ->
witness_cache_after_workspaces start ws ->journal_cache_gap log items item ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->runtime_tables_owning en bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
Step t /\runtime_tables_owning t bs tx msg fence first X /\memory t watch=memory en watch.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old RX Reg Cell Low EndWatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.QxN.journal_entry_checks as(_ & _ & _ & Closed & Good).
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
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(history_transfer_word_region X base len watch input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Pro RX Reg Cell Low ltac:(lia) EndWatch Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0)
as(_ & Own & Word).
split;[|exact(conj(Own X RX)Word)].
exact(transfer_placed input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient (readable_reserved _ _ _ _ _ _ _ SR) (or_introl RR) Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem history_destruction_transfer_region input ctxt initial k kb ws (X:word 64->N->Prop) base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
reached QG.entry_call boot main s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt & item & address & inner & Pl & Gaps & Loc0 & High & Rs & Sep).
assert(Gap:journal_cache_gap log inner item).
{ intros b0 size0 c size [(-> & ->)|(q & I & Seg)] Piece.
- exact(Loc0 c size Piece).
- pose proof(Sep q I c size b0 size0 (or_intror(or_intror Piece))Seg)as Away.
unfold segment_apart in *;tauto. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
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
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate Read].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(move_placed_word X base len watch input ctxt initial k s ws item inner address (w2n tx) kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Work Gap U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(destruction_same bs pl rows n bo arr tx log buf address msg fence first (w2n tx) kb ws item inner Before After x y eq_refl (conj Rs Pl))
(preserve_reservations_frame x y _ _ _ _ _ eq_refl X Rt) Reg Cell Low EndWatch)as((Rnew & Pnew) & Rz & Word).
split;[split;[exact Rz|]|exact Word].
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
Qed.

Theorem history_destruction_transfer input ctxt initial k kb ws (X:word 64->N->Prop) base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n watch+8<=w2n tx ->
reached QG.entry_call boot main s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch.
exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work Reg Cell Low (or_introl EndWatch)).
Qed.
End Qcqu.

Module Qb6H.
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
Import Qpu QaG5 Qbz1 QbIg Qas QY QT QU QdR QZ QaE QQ QcQ Qab Qan QJ Q9u QzQ QN Qar Qa7 Qae.
Import QcFl Qa6a Qrl QbIh QaQ Qaw QQQ Qhq QJI Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma history_destruction_warm (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->
Step z /\forall base len watch,X base len ->contained_word base len watch ->memory z watch=memory x watch.
Proof.
intros M B At Here En Run Old.
destruct Old as(Rt & item & address & inner & Pl & Gaps & Loc & High & Rs & Sep).
destruct(destruction_warm o bs pl rows n bo arr tx log buf address msg fence first (w2n tx) kb ws item inner Before After
h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run (conj Rs Pl))as((Rnew & Pnew) & _).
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

set(O:=fun b len=>X b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning y bs tx msg fence first O).
{ exact(combine_runtime_regions y bs tx msg fence first X _ (owning_state_frame x y bs tx msg fence first X eq_refl Rt) RM). }
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
- split.
+ refine(runtime_table_restriction z bs tx msg fence first O X (fun _ _ H=>or_introl H) _).
exact(warm_address_regions y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152
Hi ltac:(now rewrite Bytes) BsR TxR MsgR RO).
+ exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc(conj High(conj Rnew Sep))))).
- intros base len watch Held Cell.
exact(history_address_keeps y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152
Hi ltac:(now rewrite Bytes) BsR TxR MsgR RO base len watch (or_introl Held) Cell).
Qed.
End Warm.
End Qb6H.

Module QbY7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qbl Qpu QaG5 Qa9M QjU Qas QT QU Qap QaT QZ Qak QaE Qi5 QQ QcP QcQ Qab Qai Qan QJ Qc9 Q9u QYd Qaa QN Qa7 QG Qae.
Import Qbot Q36 Qrl QUO QaQ QsN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem history_alive_bundle input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\frozen X bs en z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
assert(Mid:C y /\frozen X bs en y).
{ pose proof(store_operand en x bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Live)as Initial.
destruct Initial as(Rt & item & address & inner & (Place & Cache) & Gaps & Loc0 & High & Rows & Sep).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_introl(conj Kp Kb)) eq_refl (proj1 I) X Rt)as(Next & Keep).
split;[split;[exact Next|]|exact Keep].
exists item,address,inner;refine(conj _ (conj Gaps(conj Loc0(conj High(conj _ Sep))))).
- exact(dispatch_optional_cache input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Layout Sponge target (or_introl(conj Kp Kb)) eq_refl Cache Place).
- exact(optional_rows input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge Before After target Kp Kb eq_refl Rows). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ intros q Tq;exact(eq_trans(f_equal(fun g=>fst g q)Data)(proj2 Mid q Tq)). }
eapply(store_operand y _ bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact(proj1 Mid)].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem history_destruction_alive input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z /\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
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
exact(history_alive_bundle input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first (ev+n2w 240)%w ws X
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Old) Run).
Qed.
End QbY7.

Module QcfO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qpu Qjw QaWx QRO QiY Qc1 QjU Qas QT QU Qap QaT Qak QaE Qi5 QQ Qa6 Qtl Qp3 Qab Qai Qan QJ Qc9 Qac Q9u QarX Qpa Qaa QN Qa7 QG.
Import Qcfy QaHy QaHx QaOv Qrl QJI QaQ QsN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem history_destruction_getter input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z /\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
destruct Old as(Rt & item & address & inner & Pl & Gaps & Loc0 & High & Rs & Sep).
destruct(destruction_getter input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first (w2n tx) ws item inner
D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound (conj Rs Pl))as((Rnew & Pnew) & _).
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

assert(Query:receipt_query y bs tx key).
{ destruct Key as[SepKey|New];[now left|right].
exact(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I))). }
pose proof(owning_state_frame x y bs tx msg fence first X eq_refl Rt)as Ry.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Visit.
split.
- split.
+ exact(proj1(receipt_getter_packet X input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry)).
+ exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(history_getter_tracked input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry).
Qed.
End QcfO.

Module Qc0C.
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
Import QatA QaKH QbSa Qacl Qc1 Qdy QcC QY QT QaW QwD Qcm Qyb Qaq Qih QaK QaE QH6 QQ Qg9 Qab Qbz Qan QJ Q9u QcFj Qhf Qi0 QN Qam Qar Qg4 Qa7 Qc7 QhI Qad Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import QaQ.
Lemma history_deletion_word {F}(s h x t:state 64 F) ev rec tail bs tx msg fence first hp site args body ls rt ret
(X:word 64->N->Prop) (watch:word 64):
runtime_tables_owning x bs tx msg fence first X ->(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
memory t watch=memory x watch.
Proof.
intros RT Low M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qdy.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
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

destruct RT as(ptr & old & fresh & warm & Now & _ & _ & _ & TF & FM & MF & FH & _).
refine(deletion_protected_word s y t ev tx msg hp watch tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
_ _).
- exists ptr;split;[exact Now|lia].
- intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) base len Seg)as(Own & Above);left;lia.
Qed.
End Qc0C.

Module Qcqv.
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
Import Qpu QaRI Qacl QaBa QaLm QaAj QaFA QaNt QiY Qc1 QGm Qa5Q QjU Qas QY QT Qah Qcm Qap Qyb QaT Qih QaK Qak QaX6 QaE QQ Qa6 QcQ Qab Qai QJ QcFk QazZ Qaa Qqy QN Qam Qha Qar Qa7 QG.
Import Qc0C Qrl QbIx Q9u Qac Qan QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem history_destruction_deletion_region input ctxt initial k kb ws X (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
reached QG.entry_call boot main s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rx & item & address & inner & Pl & Gaps & Loc0 & High & Rs & Sep).
assert(SepRows:forall q,List.In q inner ->apart_from(packet_allocations s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,packet_allocations s ev p len ->forall c sz,instance_segments item c sz ->segment_apart p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rtmp.
refine(runtime_tables_heap_frame u w bs tx msg fence first owns (Pre owns Rtmp) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rtmp.
exact(proj1(emit_relocation_step input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log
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
destruct(indexed_readable_destruct_deletion_input input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
split.
- split.
+ exact(proj1(deletion_call_reserved s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr Chain Ptr ltac:(lia) ltac:(lia) Packet Cov Dom Cells Hx At Here En Call) Prev X R0).
+ destruct(deletion_call_placed s h x z pl rows n bo arr log buf address (w2n tx) kb ws item inner ev rec tail bs tx msg fence first hp site args body ls rt v
Before After SepRows SepCache Prev (conj Rs Pl) Mh Eh Fr Chain Ptr ltac:(lia) ltac:(lia) Packet Cov
Dom Cells Hx At Here En Call)as((Rnew & Pnew) & _).
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(history_deletion_word s h x z ev rec tail bs tx msg fence first hp site args body ls rt v X watch Rx Low
Mh Eh Fr Chain Ptr ltac:(lia) ltac:(lia) Packet Cov Dom Cells Hx At Here En Call).
Qed.

Theorem history_destruction_deletion input ctxt initial k kb ws X (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
w2n watch+8<=w2n tx ->
reached QG.entry_call boot main s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low.
exact(history_destruction_deletion_region input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log R0 Incl (or_introl Low)).
Qed.
End Qcqv.

Module Qcqw.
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
Import Qpu Qacl QaBa QaLm QaAj QaFA QiY Qc1 QGm QjU Qas QY QT Qah Qcm Qap Qyb QaT Qih QaK Qak QaE QQ Qa6 QcQ Qab Qai QJ Q9u QazZ Qb6r Qaa QN Qam Qha Qar Qa7 QG.
Import QbA6 Qrl QaxM Qbtg Qa5Q Qac Qan QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem history_destruction_emit_region input ctxt initial k kb ws X (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
reached QG.entry_call boot main s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt & item & address & inner & Pl & Gaps & Loc0 & High & Rs & Sep).
assert(SepRows:forall q,List.In q inner ->apart_from(packet_allocations s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,packet_allocations s ev p len ->forall c sz,instance_segments item c sz ->segment_apart p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
destruct(destruction_emit input ctxt initial k address (w2n tx) kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here (conj Rs Pl) En Call Bound)as((Rnew & Pnew) & _).
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log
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

pose proof(emit_relocation_step input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.

pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:preserves_reservations s y bs tx msg fence first).
{ intros owns RT;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns RT))). }
split.
- split.
+ exact(saved_emitter input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Visit Fr Ex Packet Res Header Pre Call X R0).
+ exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- destruct Rt as(hp & os & fs & ws0 & Ptr & _ & Max & _ & Tx & Fm & Mf & Fh & _).
refine(emitter_older_word input ctxt initial k y z ev hp v watch D M0 Visit Fr Ex Ptr Max ltac:(lia) _ Call).
refine(separated_vector_frame s y ev rec l watch Packet Fr Slot Header _ _).
+ change(w2n hp<=scratchStart)in Max;lia.
+ intros data cap Data Size Small Heap;left;destruct(Res l data cap Slot Data Size Small Heap)as(Above & _);lia.
Qed.

Theorem history_destruction_emit input ctxt initial k kb ws X (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
w2n watch+8<=w2n tx ->
reached QG.entry_call boot main s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low.
exact(history_destruction_emit_region input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl (or_introl Low)).
Qed.
End Qcqw.

Module QbTs.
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
Import Qpu Qacl QaBa QaLm QaAj QaFA QiY Qc1 QGm QjU Qas QY QT Qah Qcm Qap Qyb QaT Qih QaK Qak QaE QQ Qa6 QcQ Qab Qai QJ Q9u QazZ Qb6r Qaa QN Qam Qha Qar Qa7 QG.
Import QbA6 Qrl QaxM Qbtg Qa5Q Qac Qan QaQ Qad.
Import QbES Qcqu Qb6H QbY7 QcfO Qcqv Qcqw Qc9 QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem history_destruction_cases input ctxt initial k kb ws (X:word 64->N->Prop) base len (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->
X base len ->contained_word base len watch ->w2n log+journal_bytes<=w2n base ->
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
reached QG.entry_call boot main s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
history_destruction_writers s watch
(fun q=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X) main s lower.
Proof.
intros D boot main builder Cache Reg Cell Low Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site f args x body ls rt v z Hit Eq Name At Here (Old & Word) En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
assert(T:QsN.tracked X bs watch)by(split;[unfold contained_word in Cell;lia|exists base,len;auto]).
change(store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory s watch).
rewrite <-Word.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(history_destruction_warm s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old)as(Post & Keep).
exact(conj Post(Keep base len watch Reg Cell)).
- destruct(history_destruction_alive input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old)as(Post & Keep).
exact(conj Post(Keep watch T)).
- destruct(history_destruction_getter input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old)as(Post & Keep).
exact(conj Post(Keep watch T)).
- exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Cache Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(history_destruction_emit_region input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(history_destruction_deletion_region input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End QbTs.

Module Qa7n.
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
Import Qpu QiY QGm Qas Qc5 QBA Qh3 Qiy QaT Qdl Qcq Qak QaE Qvf QKd QQ QcQ Qab Qai QJ Qkf Qv8 QbN1 QbTs QbES QtK QIC QpP QacE Qrl QUO Qhf QaQ QN Qam Qha QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_destruct_head (sel:word 64->N->Prop) base len watch input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
runtime_tables_owning s bs tx msg fence first sel ->cache_clear_of sel s ->
(forall p size,sel p size ->(w2n p+size<=w2n tx \/ (p=msg /\size=176))) ->
sel base len ->contained_word base len watch ->w2n log+journal_bytes<=w2n base ->
memory t watch=memory s watch.
Proof.
intros D start builder frames U P Site Fetch Run Time (Floor & Order & Handles) Links Target Journal
(rt & sk & rest & ll & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(_ & _ & (Startup & _ & Access & _) & _) &
_ & (R0 & Reads & Fields & Linked) & _) Before After Chain Nest X Hp Buf C Log Stack Owner Head RT Clean Ends Reg Cell LowBase.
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
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Head) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle_region s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Head _ RT Clean Ends C ltac:(lia) Cache).
destruct Owner as(owns & Rt & Full).
exists owns;split;[exact Rt|].
intros p r I d sz Item;exact(conj(Full ev rec tail Chain p r I d sz Item)(Stack ev rec tail Chain p r I d sz Item)). }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(EndWatch:(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176))by(unfold contained_word in Cell;destruct(Ends _ _ Reg)as[PrevBand|[-> ->]];lia).
assert(Below:w2n watch+8<=scratchStart).
{ destruct Tables as(hh & _ & _ & _ & _ & _ & Max & _ & TF & FM & MF & FH & _).
change(w2n hh<=scratchStart)in Max;lia. }
refine(history_destruction_return s watch Inv Below
(fun x y=>store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb O Before After)
frame_dispatch_call s t lower ev rec Ms (proj1(proj1 X)) (reached_root _ _) Fetch Fr Gap (executing_stack_floor s ev rec (proj1 X))
Cut (conj Seed eq_refl) _ Run).
refine(history_destruction_cases input ctxt s0 k kb ws O base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work (or_introl Reg) Cell LowBase Log (proj1 Seed) _ EndWatch Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
intros p size Rel;right;exists ev,rec;split;[now left|exact Rel].
Qed.
End Qa7n.

Module Qabn.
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
Import Qm9 QmQ Qgu Qde Qdm QaT QbF Qaq QaK QAR Qvf QbA QaR Qer QJ Qag Qag0 Qii Q6Z Qr1 QtJ QmD Qnh Qdw QN Qam Qar QG QbD Qad Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Definition history_launch_words (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->List.In(w2n op)launch_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->Keep a b.

Definition history_destruct_words (s:state 64 HostMemory.HostMemory) lower:=
forall a b,reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
(forall ev,active_child a ev ->0<cell_nat a ev 16) ->
(forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->destruct_fields a ev rec) ->
Keep a b.

Lemma history_last_writers start head lower:
reached QG.entry_call start driver head ->payment_light_sites start (lower+1) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x) ->
history_launch_words head lower ->history_destruct_words head lower ->
history_other_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros Site (_ & _ & Ready & _) Heads Launch Destroy a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 N49 N63 N59 N60 N84 Operands Diff N85.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(history_dispatch_ready start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound (fun ev A=>proj2(Operands ev A)) Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
unfold packet_writers in Writer;unfold log_bytes in NotLog;unfold launch_bytes.
cbn[List.In]in Writer,NotLog|-*.
repeat (destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End History.
End Qabn.

Module Qah5.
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
Import Qaw Qit QQJ QiY Qim Qas Qd5 Qde Qdm Qiy QbF Qdl QaK Qcq Qtm QbA QaR QcQ QsZ QxZ Qai Qer QFz Qct QJ Qac Qag Qv8 Qii Qa7n Qabn Qr1 QtJ QoC QmD QUD QtK QMx Qqi QpP Qqa Qrz Qdw Qhg Qaa QN Qam Qar QG Qaz Qad QQ2 Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Theorem history_destruct_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->

(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len /\w2n c+len<=w2n tx) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin L head a (lower+1) ->cache_clear_of sel a) ->
history_destruct_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Incl Sizes Every ClearCache.
destruct Bounds as(_ & JL & BO & _).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
pose proof(ClearCache a Origin)as Away.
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
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
destruct Bound as(hp & parts & records & zones & index & H & Frozen & Span).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own & Lo & Hi).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
refine(history_destruct_head sel c len addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E ltac:(lia) Layout (proj2(proj2(proj2 Links))) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Jname (Fields ev rec Entry Fr Space) Bl End Ca Nest Xa H BufA Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned) Storage
(runtime_subset a bs tx msg fence first sel owns R Incl) Away (fun p len0 Q=>or_introl(proj2(Sizes p len0 Q))) Own WordIn ltac:(lia)).
Qed.
End History.
End Qah5.

Module Qbb3.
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
Import Qaut QaTQ QY QT QU Qee Qh3 Qiy QaT QZ QbM Qaq Qih Qdl QaK Qjf QQ QbO Qpg Qro QaN QTC QJ Qac QaQe QtK Q3d Qi0 QmC QN QEg QaF Qjt Qad Qae Qa8.
Import Qlp QcP.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem launch_handler_word op (a out:S) ev rec lower watch:
List.In op [240;241;242;244;245;250] ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n watch+8<=scratchStart ->
evaluate(frame_dispatch_call,a)=(None,out) ->lower<=clock out ->
(forall x y r,reached frame_dispatch_call a (function_body(opcode_decl op))x ->
state_frame x=state_frame a ->evaluate(function_body(opcode_decl op),x)=(Some(panSem.Return r),y) ->
lower<=clock y ->memory y watch=memory a watch) ->
(forall x y exn,reached frame_dispatch_call a (function_body(opcode_decl op))x ->
state_frame x=state_frame a ->evaluate(function_body(opcode_decl op),x)=(Some(Exception(strlit "EvmErr")exn),y) ->
lower<=clock y ->active_child y ev /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word y /\memory y watch=memory a watch) ->
memory out watch=memory a watch.
Proof.
intros Kind Fetch M Fe Gap Low Below Call Cut Success Failed.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry frame_dispatch_call a a out _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:activation_opcode op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(opcode_installed op Valid))as Fn.
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(handler_return_gen frame_dispatch_call a en z op _ _ rv (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(memory(state_frame z)watch=memory a watch).
rewrite Fin;apply(Success x y val Visit Eq Eval).
exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval)).
- destruct(handler_exception_gen frame_dispatch_call a en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:active_child (state_frame z) ev /\
FLOOKUP(globals(state_frame z))(strlit "cur_cont")=Some(ValWord rec) /\
empty_word(state_frame z) /\memory(state_frame z)watch=memory a watch).
{ rewrite Fin;apply(Failed x y exn Visit Eq Eval).
exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval)). }
destruct Both as(Ez & Cz & Bz & Keep).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(_ & Words).
rewrite(f_equal (@memory 64 _) End:memory out=memory u).
exact(eq_trans(Words watch ltac:(lia))Keep).
Qed.
End Qbb3.

Module QbY8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA QKV QaY9 QpA QY QT Qkz QfD Qig QZ Qaq Qb5 Qcq QEs Qa4 Qlo QbC QQ QmN QqO Qab Qan QJ Qbt Qac Qag QatV QmK QN QG QgD Qao Qay.
Import Qbds QOU QaDY Qbe9 Q7v Q5O QaoB Qayi Qa8 Qdm.
Import Qamz QaTO Q46 Qad QU.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_expand_low q (start x t:S) ev rec site args p ls rt r:
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n q+8<=scratchStart ->memory t q=memory x q.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
exact(Low q).
Qed.

Lemma setup_history_watch (start s h pre:S) f0 ev rec r bs tx msg fence first q:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped start ->reached QG.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->
w2n q+8<=scratchStart ->read_watch s bs tx msg fence first q s ->
let Layout:=read_watch s bs tx msg fence first q in
(forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
forall x p ls rt out z,reached(started_prefix(function_body f0))h site x ->
scratch_watch s ev rec (ev+n2w 112)%w x ->Layout x ->
QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->finish_or_error out ->
scratch_watch s ev rec (ev+n2w 112)%w z /\Layout z) ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Below Init Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas h).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,QlA.preserves_regions s y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa8.offset_equal in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand s bs tx msg fence first q x z Below (proj1 D0) Lx). }
refine(proj2(proj1(setup_prefix_watch s ev ev ev ev ev ev rec a Fr Gap Cls Hand
Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At (((_ & Watch) & Lx) & B & A) Enter Eval Good.
assert(Keep:scratch_watch s ev rec a z /\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Site At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(expand_scratch_watch start x z s site' ev rec args p ls rt out a (proj1 M)Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev & O & R & Tr).
split.
+ exact(eq_trans(launch_expand_low q start x z ev rec site' args p ls rt out
(proj1 M)Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good Below)Prev).
+ exists O;exact(conj(proj1(launch_expand_packet O start x z ev rec site' args p ls rt out bs tx msg fence first
(proj1 M)Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good O R)) Tr).
- exact(Writers site name args W Ne Here x p ls rt out z At
(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell))
(watch_frame s bs tx msg fence first q s h Eq Init))
(conj(buffer_data_transfer s h ev MG Buf)Ah)).
Qed.
End QbY8.

Module QcfP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QavV Qc5 QY QT Qrd QU QazY Qal7 QaNC Qdm QdR QaT QZ Qaq QaK Qa4 QwW Qku QQ QmN Qauq Qab Qbz Qan QJ Qac QbL QmK QaH QzQ QN Qam Qar QwA Qao QadB QbMY QamM QoK Qay.
Import QbYg Q46 Qamz QaQ Qc1 Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Lemma launch_warm_watch (o x z:S) q ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
mapped x ->frame_record ev ->
message_setup_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
setup_key (set_locals ls(dec_clock x)) ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
read_watch o bs tx msg fence first q x ->read_watch o bs tx msg fence first q z.
Proof.
intros Mx Fr Px (addr & Key & Rel) Enter Run Flow Old.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm y z ex(proj1 Mx)Run). }
pose proof(message_setup_same x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct(watch_frame o bs tx msg fence first q x y eq_refl Old)as(Eq & X & Rt & LowQ & base & len & Held & Cell).
pose proof(proj1(launch_warm_packet X y z ev rec addr v bs pl rows n bo arr tx log builder msg fence first Fr Mx Py Rel Key Run X Rt))as Post.
split;[|exists X;split;[exact Post|split;[exact LowQ|exists base,len;auto]]].
refine(eq_trans _ Eq).
destruct Py as(_ & _ & (Act & _) & _ & a & b & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).

destruct Rt as(h & os & fs & ws & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Gr & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
inversion Warm as[|spec peer specs peers Pair Rest];subst ws.
pose proof Pair as((_ & Slot) & _).
change(gas_cell y msg 152=Word(table_address peer))in Slot.
assert(I:List.In peer((os++fs)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Same.
pose proof(reusable_address_unique y hp hp a peer (proj1 Row)(proj1(proj1 Gr _ I))Same)as Id.
subst peer.
destruct(Bounds base len Held)as(Low & Span & Top).
refine(warm_address_keeps_segment y z ev hp a addr v base len Mx Act
(conj (scalar_frame_access y ev 168 Mx Fr ltac:(lia) eq_refl) S168) Key(proj1 Row)Hp Lim Run
Low Span Top (proj1(apart_as_segments _ _)(proj2(proj1 Gr _ I)) _ _ Held) q Cell).
Qed.
End QcfP.

Module QbET.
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
Import QkH Qy0 Qaw Qpu Qa27 Qa8s Qc1 Qas QT QU QaEo Qap Qak QL8 QL7 Qi5 Qsl QQ QcP Qa6 Qab Qai QJ QhL Qg2 Qac Qamz QbJw Qaa QaH QaQ QN QG Qaz Qao QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem history_lookup_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,lookup_key s bs tx key ->has_word s(strlit "addr")key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall X,runtime_tables_owning s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) Query)as(Tx & Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _) RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
}
intros a (Lo & b & len & R & C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.

Theorem history_ext_lookup input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall origin addr,w2n(block_key_address bs)+64<=w2n addr ->
read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run origin addr Above Watch.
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
pose proof(launch_account_packet (fun _ _=>True) input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front & owns & R & Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_lookup_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge target Key Kaddr
(conj RMen(conj(linked_cache_state_frame ex en _ _ eq_refl C)Idxen)) owns R addr Tr)as Kept.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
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
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order) Me2 Sk Body2)as Keep.
destruct(Keep owns (preserve_reservations_frame z en2 bs tx msg fence first eq_refl owns Rz))as(R2 & Words).
apply(watch_frame origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
apply(watch_frame origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_ & ptr & len & O & Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End QbET.

Module Qcqx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc5 QT Qpy QazY Qdm QaT Qaq QSl Qcq Qak QaBc QKd QwW QQ Qab Qai QJ Qac Qag QbwD QaJE QmK Qaa QaH QN QG Qao QadB QamM QoK Qay.
Import Qamz QbET Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QY QauZ Qa4 QaFF Qawn QaQ1 Qjf QCJ QUZ Qb5 QmN Qan Qs5.
Lemma external_site_watch (o:S) watch input ctxt s0 k lower (x z:S) bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ->
w2n(block_key_address bs)+64<=w2n watch ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl (key & Floor & Order & (R & C & Idx) & Addr & Lookup) Above Old.
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(history_ext_lookup input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run o watch Above (watch_frame o bs tx msg fence first watch x en eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.
End Qcqx.

Module Qc0D.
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
Import QaJw QRm QQ QJ QN Qad Qay.
Import Qamz QE8 Qxu Qbk QsN.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table guestAst.

 
Lemma price_watch {F}(s t o:state 64 F) ret bs tx msg fence first q:
mapped s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
guest_arenas z /\read_watch o bs tx msg fence first q z) ->
read_watch o bs tx msg fence first q t.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>guest_arenas z /\read_watch o bs tx msg fence first q z).
refine(proj2(price_suffix s t ret P M Run _ (fun x H=>proj1 H) _ Code)).
- intros x y G D B (A & Eq & owns & R & Tr).
split.
+ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd G:globals y=globals x);exact A.
+ split;[now rewrite(f_equal fst G:memory y=memory x)|].
exists owns;exact(conj(owning_data_same x y bs tx msg fence first owns R G D B) Tr).
- intros x y (hp & stop & Frame & Keys & _)
((p & fp & sp & (Ptr & Fp & Sp) & L & _ & A & B & C & _ & Align) & Eq & owns & R & Tr).
pose proof(tracked_below x bs tx msg fence first owns hp q R (table_heap_before _ _ _ _ Frame) Tr)as Fit.
pose proof(owning_heap_frame x y bs tx msg fence first owns hp stop R Frame)as Post.
destruct Frame as[H T Al [Lo Hi] _ _ _ _ Keep].
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
split.
+ exists stop,fp,sp;split.
* unfold arena_pointers;rewrite (Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr")) by discriminate;exact(conj T(conj Fp Sp)).
* change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+ split;[exact(eq_trans(Keep q Fit)Eq)|exists owns;auto].
Qed.
End Qc0D.

Module Qcqy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaP4 Qc5 QY QT Qrd QU Qkz QRm Qax Qdm QaT QZ Qaq QSl Qcq Qak Qi5 QbbU QaBc Qa4 QKd Qa4B Qa8y Qs5 QwW QQ QcP Qab Qai Qawg Qan QJ Qac Qag QbwD QcEx QaIZ QmK Qaa QaH QN QG QwA Qao QadB QamM QoK Qay Qae.
Import Qamz QbJx Qc0D Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qb5 QmN Qbu QCJ Qjf QaXP Qawn QaJD QaQ1.
Lemma launch_delegation_watch (o:S) watch mark input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(((op=244 \/op=250) /\launch_fn op=f0 /\mark=started_mark) \/
((op=241 \/op=242) /\opcode_decl op=f0 /\mark=funds_mark)) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall site x args p ls rt r z,reached(before_mark mark(function_body f0))e site x ->
calls_here site(strlit "calculate_delegation_cost")args ->
QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n(block_key_address bs)+64<=w2n watch ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 site x args p ls rt r z At Here Enter Run Flow Above Old.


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
refine(price_watch en z o rv bs tx msg fence first watch Mx Run _).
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
pose proof(inner_ext_setup input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Fe ltac:(lia)
(message_setup_same x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
(lookup_indexes_data x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl) Order Arg0 (proj1 Range)(proj2 Range) Body)
as(Arena & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & _ & _ & Fit & Top & _) & _).
split;[exact Arena|].
exact(history_ext_watch input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig
D (reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Rm Cache Idx Order Arg0 (proj1 Range)(proj2 Range) Body o watch Above
(watch_frame o bs tx msg fence first watch x inner eq_refl Old)).
Qed.
End Qcqy.

Module QbEU.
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

Import QOU Qc5 QY QT Qkz QazY Qdm QaT QZ Qaq QSl Qjf Qcq Qak QaE QaBc QbC QKd Qs5 QQ QcP Qab Qai QJ Qac Qag Qa4F QcED QcpZ QcEF QmK Qaa QaH QN QG Qaz QadB QamM QoK Qay.
Import QwW Qa0R QbY8 QcfP Qamz Qcqx Qcqy.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_setup_watch watch input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
w2n watch+8<=scratchStart ->w2n(block_key_address bs)+64<=w2n watch ->
read_watch a bs tx msg fence first watch a ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall pre r,evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->read_watch a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:launch_fn op=opcode_decl op)by(destruct Lop as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(setup_history_watch start a h pre _ ev rec r bs tx msg fence first watch Kind M Root Eq Fr Gap Ex Pb Arena Below Init _ Run Flow).
intros site f args W Ne Here x p ls rt out z At ((Sx & Bank & Cell) & Bx & Ax) Lx Enter Eval Good.
assert(SlotAbove:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(early_record_writer input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz & _) & Bz & Az) & Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ SlotAbove)Cell)]].
assert(B:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply Keep.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(quiet_warm_origin a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup & Key).
exact(launch_warm_watch a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out
(path_mapped _ _ _ _ Mh At) Fr Setup Key Enter Eval Good Lx). }
destruct(handler_setup_writer f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch started_mark input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low (or_introl(conj Lop(conj Lf eq_refl))) Mh Eq Fr Gap Ex Arena Lay Links W1 W2
site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(cut_invocation_anchor a u h x z started_mark _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz & Rp).
destruct Lay as(Floor & Order & Ind & Handles).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Mh At) Enter Eval Good _ Above Lx).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
rewrite <-Lf in At,Root,Cbk.
refine(fixed_early_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site (strlit "ext_code_of") args p ls rt
D U P Lop Mh Fr Floor Order J Cbk Root At _ (or_introl eq_refl) Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End QbEU.

Module Qbjs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc5 QY QT Qrd QazY Qal7 QaT QZ Qaq Qb5 Qanm QKd Qayj QwW QQ QmN Qai Qan QJ Qbt Qac QmK QaH QN QG QwA QadB QoK Qbfh Qay.
Import QaP Qae.
Import Qag Qh3 Qbb3 QbEU Qamz QbtI Qaz Qdm QsN Qad Qjf.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qs5 Qa4 QaBF Q7Y QaQ QbAY QbAZ Qboi Qab Qcq Qak QaQb QaBc QcP QbO QgD Qaa.

Lemma history_quiet_dispatch watch input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
w2n(block_key_address bs)+64<=w2n watch ->
read_watch a bs tx msg fence first watch a ->memory u watch=memory a watch.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above Init.
pose proof Init as(_ & owns & R & Tr).
pose proof Tr as(Min & _).
pose proof R as(hp & _ & _ & _ & Ptr & _ & Max & _).
pose proof(tracked_below a bs tx msg fence first owns hp watch R Ptr Tr)as End.
assert(Below:w2n watch+8<=scratchStart)by(change(w2n hp<=scratchStart)in Max;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached QG.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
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
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Loc:launch_location ev watch 0)by(right;now rewrite(proj1 WORD_ADD_0)).
assert(Handler:forall h y r,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(r,y) ->
finish_or_error r ->memory y watch=memory a watch).
{ intros h y r At Eq Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(f_equal(@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals a)as MG.
pose proof(executing_stack_data a h ev rec MG Ex)as Sh.
pose proof(buffer_data_transfer a h ev MG Pb)as Bh.
assert(Ah:guest_arenas h)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
assert(Keep:gas_cell y watch 0=gas_cell h watch 0).
{ refine(quiet_handler_after_prefix watch 0 start h y _ ev rec r Kind (proj1 M) Root Mh Fr Gap Loc _ Sh Bh Ah Run Flow _).
- intros pre rr Pre Good;split.
+ exact(light_launch_prefix_keep start h pre h _ ev rec rr Kind (proj1 M) Root Mh Fr Gap
(WWcb h _ Kind At Root Eq) (conj(conj Sh(fun _ _=>eq_refl))(conj Bh Ah)) Pre Good).
+ unfold gas_cell;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj1(quiet_setup_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h At Eq pre rr Pre Good)).
- intros en mid flag Inner Live Quiet Generic Good.
pose proof(reached_trans _ _ _ _ _ _ At Inner)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
apply(generic_exit_pointer_at watch 0 en mid h ev rec flag Me Fr Loc Gap Live Generic Good).
intros ->.
destruct(generic_publication_records input ctxt s0 k lower en mid ev rec D
(reached_trans _ _ _ _ _ _ Site Hit)Me (proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet) U P
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Generic))Generic)
as(_ & child & cr & cm & _ & _ & _ & _ & _ & _ & _ & Words & _).
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a (proj1 Ma) Site (ex_intro _ _ (ex_intro _ h(conj Kind(conj At Inner))))
bs tx msg fence first owns R watch Min (ex_intro _ hp(conj Ptr(conj End Max)))). }
unfold gas_cell in Keep;now rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep. }
refine(launch_handler_word op a u ev rec lower watch _ Fa Ma Fr Gap (executing_stack_floor a ev rec Ex) Below Body Low _ _).
- destruct Lop as[->| ->];cbn[List.In];auto 8.
- intros h y r At Eq Run _;exact(Handler h y _ At Eq Run Logic.I).
- intros h y exn At Eq Run _.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(f_equal(@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals a)as MG.
assert(Ah:guest_arenas h)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
destruct(launch_throw_light start h y _ ev rec exn Kind (proj1 M) Root (path_mapped _ _ _ _ M Root) Fr Gap
(WWcb h _ Kind At Root Eq) (executing_stack_data a h ev rec MG Ex)(buffer_data_transfer a h ev MG Pb) Ah Run)
as((((Ev & Cur & Empty & _) & _) & _) & _).
exact(conj Ev(conj Cur(conj Empty(Handler h y _ At Eq Run eq_refl)))).
Qed.
End Qbjs.

Module QaeN.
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
Import Qaw Qit QQJ QiY Qim Qas Qd5 Qde Qdm Qiy QbF Qdl QaK Qcq Qtm QbA QaR QcQ QsZ QxZ Qai Qer QFz Qct QJ Qac Qag Qv8 Qii Qa7n Qabn Qr1 QtJ QoC QmD QUD QtK QMx Qqi QpP Qqa Qrz Qdw Qhg Qaa QN Qam Qar QG Qaz Qad QQ2 Qdp Qae.
Import Qm9 QAR QaT QQ Q6Z QUi Q2f Qav Qak Qbjs Qab.
Import QbD.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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

Definition history_paid_creation_words (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->Keep a b.

Theorem history_quiet_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_paid_creation_words head lower ->
history_launch_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold launch_bytes in Byte;cbn[List.In]in Byte;intuition congruence. }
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a lower M (Qav.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia) _).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End QaeN.

Module QbY9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qa8s QaAi QiY QY Qpy Qap QaK Qcq Qi5 QZV Qawn QaVL QaxS QaOv QaHx Qpa QaH.
Import QUZ QOU Qade QCJ Qc5 QT Qrd QU Qal7 Qdm QaT Qaq QSl Qjf Qa4 QKd QwW QQ Qab QbND QaFF Qai Qan QJ Qac Qag Qaa QN QG Qao QamM QoK Qay.
Import Qbhm QbET QaHy Qamz QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_lookup_packet_watch (o:S) watch input ctxt s0 k lower (x z:S) bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(receipt_query x bs tx key \/ lookup_key x bs tx key) ->has_word(set_locals ls(dec_clock x))(strlit "addr")key ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg (Old & X & Rx & Track).
pose proof(proj1(receipt_lookup_packet (fun _ _=>False) input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg X Rx))as Rz.
split;[|exists X;exact(conj Rz Track)].
refine(eq_trans _ Old).
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(watch_frame o bs tx msg fence first watch x en eq_refl (conj Old(ex_intro _ X(conj Rx Track))))as(_ & Y & Ry & Ty).
destruct Query as[Query|K].
2:{ exact(history_lookup_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key (lookup_key_data x en _ _ _ K eq_refl eq_refl eq_refl) Arg Ien Y Ry watch Ty). }
assert(Q:receipt_query en bs tx key).
{ destruct Query as[Low|(Tx & Bl)];[now left|right].
exact(conj(table_resident_key_frame x en _ _ _ _ eq_refl Tx)(table_resident_key_frame x en _ _ _ _ eq_refl Bl)). }
exact(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien Y Ry watch Ty).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.

Lemma sender_lookup_packet_watch (o:S) watch input ctxt s0 k lower op (h x z:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell x pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first x addr) ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(sender_lookup_address op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
exact(receipt_lookup_packet_watch o watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz (path_mapped _ _ _ _ M At) Entry Run Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Arg).
Qed.

Lemma paid_sender_site_packet_watch (o:S) watch input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
refine(sender_lookup_packet_watch o watch input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz Run Fl (proj1 Lay) Op Me Fr _ At Yes Here En Ix _).
- unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)).
Qed.
Lemma paid_nested_packet_watch (o:S) watch input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
calls_here site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(funds_setup op)e site v ->
QJ.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->finish_or_error res ->
read_watch o bs tx msg fence first watch v ->read_watch o bs tx msg fence first watch fin.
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
refine(receipt_lookup_packet_watch o watch input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved (reached_trans _ _ _ _ _ _ Site Rp) Lz Mv Entry Run Fl Floor Ien (or_intror Target) _).
destruct Here0 as(_ & <-).
destruct Entry as(vals & Av & L & _).
change(extra.OPT_MMAP (eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _;reflexivity|discriminate L].
Qed.
End QbY9.

Module QcFB.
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
Import QkH Qbl QaPc QbSF QaDY Q5O QU Qap Qak Qi5.
Import QaAO QUZ QOU QiY Qade QCJ Qc5 QT Qrd Qkz Qpy Qal7 Qdm QaT QZ Qaq Qb5 QSl Qjf Qcq Qa4 QNH QKd Qs5 QwW QQ QcP QmN Qab QaVK Qawn Qai Qaf Qan QJ Qac Qag Qbq6 QcFm Qbhm Qaa QaH QN QG Qao QamM QoK Qay Qae.
Import Q36 Qamz QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_alive_read (o:S) watch input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
w2n watch+8<=scratchStart ->read_watch o bs tx msg fence first watch en ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run Below Old.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
destruct(watch_frame o bs tx msg fence first watch en x eq_refl Old)as(Eq & X & Rx & Track).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B (N.le_trans _ _ _ Time Ck) Sponge target (or_introl(conj Kp Kb)) eq_refl (proj1 I) X Rx)as(Next & Keep).
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(watch_frame o bs tx msg fence first watch last _ _ _);[reflexivity|].
refine(watch_operand o bs tx msg fence first watch y last Below _ _).
- refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal (fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
- split;[exact(eq_trans(Keep watch Track)Eq)|exists X;exact(conj Next Track)].
Qed.

Lemma paid_alive_watch (o:S) watch input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(funds_setup 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
w2n watch+8<=scratchStart ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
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
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
intros Below Old.
exact(history_alive_read o watch input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D (reached_trans _ _ _ _ _ _ Site Rp) U Saved Lz Floor Ien Arg Range Run Below
(watch_frame o bs tx msg fence first watch x inner eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End QcFB.

Module QcFC.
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

Import QUZ QCJ Qc5 QT Qdm QaT Qaq Qb5 QSl Qjf Qcq Qak Qa4 QKd QwW QQ QmN Qab Qawn QaFF Qai Qan QJ Qac Qag Qamz Qcqx QcfP Qcqy Qbb2 Qaa QaH QN QG Qaz QamM QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma paid_setup_read_watch watch input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
w2n(block_key_address bs)+64<=w2n watch ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
forall x p ls rt out z,reached(funds_setup op)h site x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->finish_or_error out ->
read_watch a bs tx msg fence first watch x ->read_watch a bs tx msg fence first watch z.
Proof.
intros D start U P Site Body Low Lop Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above h Hit Eq site f args W Ne Here x p ls rt out z At Enter Eval Good Lx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(paid_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(paid_bundle_warm_origin a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup & Key).
exact(launch_warm_watch a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out
(path_mapped _ _ _ _ Mh At) Fr Setup Key Enter Eval Good Lx). }
destruct(handler_setup_writer f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch funds_mark input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low (or_intror(conj Lop(conj eq_refl eq_refl))) Mh Eq Fr Gap Ex Arena Lay Links W1 W2
site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(cut_invocation_anchor a u h x z funds_mark _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz & Rp).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Mh At) Enter Eval Good _ Above Lx).
refine(fixed_paid_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site (strlit "ext_code_of") args p ls rt
D U P Lop Mh Fr Floor Order J Cbk Root At _ (or_introl eq_refl) Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End QcFC.

Module QbtY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA QaAO QKV QUZ QbeX Qbe9 QaDY Q7v QOU QiY Q5O QaoB QCJ Qc5 QT Qkz Qax Qdm QaT Qaq Qb5 QSl Qjf Qcq Qlo QbC QKd Qs5 QQ QmN Qab Qawn QaQa Qai Qan QJ Qac Qag Qcqh Qcqi Qcqj QaQ1 Qbds Qaa QaH QN QG QgD QamM QoK Qay Qa8.
Import QbY9 QcFB QcFC Qamz QbY8 Qaz.
Import Qade.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_setup_watch watch input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
w2n watch+8<=scratchStart ->w2n(block_key_address bs)+64<=w2n watch ->
read_watch a bs tx msg fence first watch a ->
forall pre r,evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
read_watch a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below Above Init pre r Run Flow.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:state_frame e=state_frame a)by exact Fe.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>read_watch a bs tx msg fence first watch y).
assert(MG:memory_globals e=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas e).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,QlA.preserves_regions a y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(creation_site a ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
set(q:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qa8.offset_equal in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand a bs tx msg fence first watch x z Below (proj1 D0) Lx). }
refine(proj2(proj1(funds_prefix_watch a ev ev ev ev ev ev rec q Fr Gap Cls Hand
Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At (((_ & Watch) & Lx) & B & A) Enter Eval Good.
assert(Keep:scratch_watch a ev rec q z /\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ SiteE At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(expand_scratch_watch start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev & O & R & Tr).
split.
+ exact(eq_trans(launch_expand_low watch start x z ev rec site' args p ls rt out
CodeStart Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good Below)Prev).
+ exists O;exact(conj(proj1(launch_expand_packet O start x z ev rec site' args p ls rt out bs tx msg fence first
CodeStart Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good O R)) Tr).
- assert(Wm:member_name setup_writers name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+ destruct(paid_target_writers x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
(or_introl(conj eq_refl eq_refl)) x p ls rt out z At (conj Ix eq_refl) Enter Eval Good)as(((Sz & _) & Bz & Az) & Slot).
destruct(creation_site z ev rec 112 Fr Gap Sz eq_refl)as(_ & _ & _ & _ & _ & Apart & _).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+ destruct Wm as[Wr|[->|[-> ->]]].
* exact(paid_setup_read_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above e Rl Fe site name args Wr Ne Here x p ls rt out z At Enter Eval Good Lx).
* destruct(sender_site site)eqn:Yes.
-- exact(paid_sender_site_packet_watch a watch input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt out z At Enter Eval Good Lx).
-- exact(paid_nested_packet_watch a watch input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At Enter out z Eval Good Lx).
* exact(paid_alive_watch a watch input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here x p ls rt out z At Enter Eval Good Below Lx). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))
(watch_frame a bs tx msg fence first watch a e Eq Init))
(conj(buffer_data_transfer a e ev MG Pb)Ah)).
Qed.
End QbtY.

Module Qcqz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Q2U Qj2 Qjw QacD Qaxp Qc1 Qafi Qh4 QfE Qas QY QT Qah Qav QdM QaT Qaq Qbg QaV QaK Qak Qbb Qq1 QaE QKm Qcb Qbr Qa4 QQ QcP Qa6 Qab Qai Qbz Qdc QeM Qex QNq Qaf Qan QxN QJ Qc9 Qrl QUO QaEy Qaa QaQ QN Qam Qha QG Qaz Qbv.
Import Qs0 Qak5.
Open Scope N_scope.
Import QFN QxE Qar.
Import Qb6G Q2V QiY.
Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

Theorem history_switch_word (X:word 64->N->Prop) base len watch builder input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
runtime_tables_owning en bs tx anchor fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n watch+8<=w2n anchor+176 ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
runtime_tables_owning t bs tx anchor fence first X /\memory t watch=memory s watch.
Proof.
intros D start U P Pro RX Region Cell LogEnd EndWatch Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.QxN.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qj2.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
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
destruct(ProofBatch0089.Qaxp.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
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
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
destruct(history_transfer_word_region X base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient
D At (Preserve X RX) Region Cell LogEnd ltac:(lia) (or_intror EndWatch) Initial U P Run Time Sponge Sender Recipient
(readable_key_keep en m _ _ _ _ _ sender Preserve SR)
(readable_key_keep en m _ _ _ _ _ recipient Preserve RR)
Order ltac:(rewrite G;exact Buf) Before BeforeTx ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))
as(_ & Own & Word).
exact(conj(Own X(Preserve X RX)) Word).
Qed.
End Qcqz.

Module QcqA.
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



Import QaEr Qahh QfE QY QHp Qbb Qq1 Qqk Qqy Qlm QaS.
Import QaL5 QaL6 Qc1 Qai Qbg.
Import QaAN QaxM QaW Qxu Qt6 Qbk.
Import QeT.
Import QaZf QaWw QKw Qjv QcC Qcv Qav Qe6 Qdc Qql.
Import Qa0D QaJy Qel Qc8 QdM Qor Qpr Qak Qab QeM QoT Qr4 QUg Qaf Qan Qbt Qag QS8 Qaa QG Qrc.
Import QIc Qabj Qaus QaE.
Import QaIQ QaLl.
Import QYQ Q8L Qa5M Qago Qas QT Qah Qee QfD Qff Qcm QZ QbM Qaq QaK QbS Qa4 QQ Qex QJ Qac QN Qha QaaN QsB Qs2 Qjt Qae.
Import QxP Qam Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Context (watch:word 64).
Hypothesis WatchLow:w2n bs<=w2n watch.
Hypothesis WatchHigh:w2n watch+8<=w2n msg+176.
Local Abbreviation Both:=(fun x:S=>Ready x /\memory x watch=memory pre watch).
Lemma history_paid_growth (x y:S) hp stop:
Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros (R & K) H;split;[exact(paid_heap_growth pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
pose proof(proj1(proj1 R))as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & Top & FH & _).
pose proof(table_heap_before _ _ _ _ H)as Eq.
unfold heap_ptr_at in Ptr,Eq;rewrite Ptr in Eq;injection Eq as <-.
exact(eq_trans(table_older_words _ _ _ _ H watch ltac:(lia)) K).
Qed.
Lemma history_paid_emit input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Both x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(history_paid_growth x y hp top Init _).
constructor;first[assumption|idtac].
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- intros a Low.
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma history_paid_dispatch input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qc8.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x _ ls rt r y At (proj1 Init) Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
split;[exact Post|].
exact(eq_trans(paid_dispatch_word input ctxt s0 k p en child bs hp watch r y D Root Visit A Fr Bs Ptr Lim WatchLow ltac:(lia) Run Flow)(proj2 Init)).
Qed.
Lemma history_paid_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(eq_trans(f_equal(fun m=>fst m watch)E) Old).
Qed.
Lemma history_paid_prologue input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both s ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:checked_effects prologue_mutates prologue=true)by(vm_compute;reflexivity).
refine(checked_effects_sound prologue p Both history_paid_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At Was Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good Was).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qc8.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(history_paid_emit input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv D M
(reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F (history_paid_data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev) Body).
Qed.
Lemma history_paid_both_frame (x y:S):state_frame y=state_frame x ->Both x ->Both y.
Proof.
intros E (R & W);split.
- exact(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(eq_trans(f_equal(fun u=>memory u watch)E) W).
Qed.
Lemma history_paid_scratch (x y:S) ev rec:
Both x ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,handler_outside ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros (R & Old) Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & MF & FH & _).
pose proof(paid_scratch_post pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
transitivity(memory x watch);[|exact Old].
assert(Bound:w2n watch+8<=w2n hp)by lia.
apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
rewrite Eq,frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;rewrite Eq,frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma history_paid_start (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Both z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(history_paid_both_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S0.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(history_paid_both_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(history_paid_scratch st u ev rec (history_paid_both_frame z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(history_paid_both_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
refine(history_paid_scratch before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End QcqA.

Module QbtZ.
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
Import QasZ QaLl QaJy Qa5M QazF Qaq0 Qor QZ Qbg QbS QaY.
Import Qa0C Qa3g Qbn1 QxP QOU QaCw.
Import QYQ Q2V Qahh QbqH Q8L Qay3 Qc1 Qas QY QT QaT Qaq QaK Qak Qa4 QQ Qab Qai Qex Qan QJ Qc9 Qac Qag QaCD Qrl Qqk Qaa QaQ QN Qha QG Qlm.
Import QaZm Qcqz QcqA QaE Qam Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).



Lemma history_paid_packet (X:word 64->N->Prop) base len watch input ctxt s0 k lower (en t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start begin_generic en ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_packet_entry en t ->
runtime_tables_owning pre bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
memory t watch=memory en watch.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
Ptr & Mode & Args & Keys & Older) Owners Region Cell LogEnd WL WH.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
enough(Out:Ready final /\memory final watch=memory pre watch).
{ rewrite(f_equal fst End:memory t=memory final),(f_equal fst Data:memory en=memory pre).
exact(proj2 Out). }
refine(history_paid_start pre bs pl rows n bo arr tx log builder msg fence first watch WL WH entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(Word:memory p watch=memory pre watch).
{ destruct(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & BT & TF & FM & Top & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
rewrite(f_equal memory E:memory p=memory entry),Older by lia.
now rewrite(f_equal fst Data:memory en=memory pre). }
refine(history_paid_prologue pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed Word) Body Flow TimeP _
(history_paid_dispatch pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k p child D Visit A Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good Prev.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
Me Data (eq_trans Di Dom) (eq_trans Bi Byte) At Keys Older Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & K1 & K2).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(eq_trans _ (proj2 Prev)).
exact(proj2(history_switch_word X base len watch builder input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit (proj1(proj2 Seed) X Owners) Region Cell LogEnd WH Body TimeP A Fr (eq_trans(Cells _ _)Ptr)
(proj1 Seed) ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) K1)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) K2)
site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End QbtZ.

Module QbxD.
Import Qbg Qab QcP.
Import QaK Qlm QaZm Qay3 QavA Qha QaQb Qbou Qaa QaY Qag QOU Qan.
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
Import QaqX QawF QCJ Qaq Qa4 Qs5 QaL Qag QblM QaBF Qi0 Qam Qae.
Import QUZ QavA QiY QlG Qc5 QY QT Qdm Qiy QaT QaQb QaK Qjf Qcq QbC QKd QQ QcP QcQ QbO Qab QaBE Qai QJ Qac Qai3 Qbfp Qbfq Qbfr Qa8A QaQ1 QJ9 QatV Qa4E QaJC Qhf Qaa QaH QN Qha QG QoK Qay.
Import QbqU QbtY QbtZ Qamz QaQ QaE Qaz Qap Qak.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma history_paid_dispatch_word (owns:word 64->N->Prop) b len q input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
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
runtime_tables_owning a bs tx msg fence first owns ->owns b len ->contained_word b len q ->
w2n log+journal_bytes<=w2n b ->w2n(block_key_address bs)+64<=w2n b ->w2n q+8<=w2n msg+176 ->
memory u q=memory a q.
Proof.
intros D start U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields R Own InQ JL BL WH.
assert(Base0:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
pose proof(N.le_trans _ _ _ Base0(proj1 Lay))as Base.
pose proof InQ as(Lo & Hi).
pose proof RM as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
pose proof(proj1(proj1(proj2 Lay)))as KeyFloor.
assert(WL:w2n bs<=w2n q)by lia.
assert(Below:w2n q+8<=scratchStart)by lia.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached frame_dispatch_call a(function_body(opcode_decl op))e ->
state_frame e=state_frame a ->QaBE.paid_ready e(opcode_decl op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables & Journal & Key).
exact(readable_input_rows e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
enough(Keep:gas_cell u q 0=gas_cell a q 0)by(unfold gas_cell in Keep;now rewrite(proj1 WORD_ADD_0)in Keep).
refine(paid_dispatch_at q 0 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Ready _ _ _).
- right;now rewrite(proj1 WORD_ADD_0).
- intros e Rl Fe pre rr Pre Good.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
split;[exact(proj1(paid_setup_pointer input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
refine(proj1(paid_setup_watch q input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below ltac:(lia) _ pre rr Pre Good)).
split;[reflexivity|exists owns;split;[exact R|split;[exact WL|exists b,len;auto]]].
- intros e Rl Fe en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
unfold funds_setup in Pre;rewrite Pre in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Pre Time)as(Tables & Journal & Key).
pose proof(paid_keys_from_path e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(reached_trans _ _ _ _ _ _ Rl Hit)as At.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Call))as TimeEnd.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men (proj2(proj2 Bank))
Fr Gap (proj1(proj1 Bank))(or_intror Rows) U P TimeEnd Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp & _ & Bp & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
pose proof(proj1(paid_setup_reservations (fun _ _=>True) input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
refine(history_paid_packet pre bs pl rows n bo arr tx log builder msg fence first owns b len q input ctxt s0 k lower en mid
D U P Root Same De Be _ Base Tables Journal Keys Entry Rp Own InQ JL WL WH).
unfold begin_generic;rewrite Call;exact TimeEnd.
Qed.
End QbxD.

Module Qae2.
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
Import Qit QUi QUZ QmQ QiY Qgu Qas QT Qd5 Q2f Qde Qav Qdm QaT Qbf QbF Qaq Qdl QaK Qjf Qcq Qak QAR QbA QQ QaR QcQ QiR QxZ Qai QaN Qer Qct QJ Qac Qag Qii Q6Z QbxD QaeN Qr1 QtJ QoC QmD Qnh QMx Qhu Qqa Qrz Qdw Qhg Qaa QN Qam QtQ Qha Qar QG QaF QbD Qaz Qad QQ2 Qdp Qay Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma history_paid_fields (start head a b:state 64 HostMemory.HostMemory) Live lower (op:word 8):
reached QG.entry_call start driver head ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x) ->
selected_transfer_targets start (lower+1) ->
history_dispatch_edge Live head a b lower ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->(w2n op=241 \/w2n op=242) ->evaluate(frame_dispatch_call,a)=(None,b) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer a ev ->guest_arenas a ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl (w2n op)))h ->
state_frame h=state_frame(dispatch_entry a(n2w (w2n op))) ->
forall pre,evaluate(funds_setup (w2n op),h)=(None,pre) ->lower+1<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0).
Proof.
intros Root Heads Paid (x & pc & Prefix & Past & On & Run & Again & Time & -> & Pc & NC) Site Fetch No Op Body ev rec Ex Fr Gap Buf Arena h AtH En pre Exec Cut.
assert(Writer:List.In(w2n op)packet_writers)by(destruct Op as[->| ->];unfold packet_writers;cbn[List.In];auto 20).
set(y:=leave_dispatch(dec_clock x)b pc)in *.
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Paid head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia)) W pc b op AS (NC j)
N1 N2 ltac:(intros[I _];contradiction) NK Pc (reached_trans _ _ _ _ _ _ Root Site) Body eq_refl Fetch Op ev rec Ex Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Exec Cut))).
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

Definition history_creation_words (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->(w2n op=240 \/w2n op=245) ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->Keep a b.

Theorem history_paid_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start (lower+1) ->saved_pair_words QG.entry_call start (lower+1) ->
reached QG.entry_call start driver head ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_creation_words head lower ->
history_paid_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
tauto. }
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a (lower+1) M (Qav.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & _ & Launch & _).
pose proof(proj1(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query))))as Paid.
pose proof(history_paid_fields start head a b L lower op Root (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_ & JL & BO & _).
exact(history_paid_dispatch_word owns c len addr input ctxt s0 k (lower+1) a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Jname Fields R (Incl c len Own) WordIn ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
End History.
End Qae2.

Module QbZa.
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
Import Qbbz Qjw Qasf Qa5O QUj Qavz Qa5K Qavy QiY QxP Qc1 QfE QT Qyj QU Qal6 Qap QaT Qak QHp QQ QcP Qab Qai QJ Qac Qag Qaa QN Qha QG Qam Qbk Qad.
Import ReceiptHistoryCoveredTransfer Qcqt ReceiptHistoryRelocationStep QcfN QaE Qaz QaQ QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_indexed_commit input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_modify_state_commit) en ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "addr")addr ->readable_key bs tx msg fence first en addr ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
history_relocation_step log en t bs tx msg fence first.
Proof.
intros D start Site Path (R & Ix & Fields & Links) J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:separated_account_commit_key tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(history_covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(history_created_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem history_nonce_word (X:word 64->N->Prop) base len watch input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached QG.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory t watch=memory s watch.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time RX Reg Cell JL BL WL WH.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\preserves_reservations s z bs tx msg fence first /\
memory z watch=memory s watch).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Created). }
pose proof(proj1(proj2 L))as ReadIx.
pose proof(transfer_getter_tracked input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia) Floor ca (readable_key_reads bs tx msg fence first g ca Kg ReadIx) Arg
(conj(proj1 L)ReadIx) X (preserve_reservations_frame s g _ _ _ _ _ E X RX) watch
(conj WL(ex_intro _ base(ex_intro _ len(conj Reg Cell)))))as W.
assert(Both:Tables z /\preserves_reservations g z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(separated_creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New & Keep & Words);auto.
- destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New & Keep & Words);auto. }
destruct Both as(New & Keep & Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(created_key_keep g z _ _ _ _ _ _ Keep Created).
- split;[|rewrite W,(f_equal memory E:memory g=memory s);reflexivity].
exact(preserve_reservations_trans s g z _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Keep). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz & Wz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(history_indexed_commit input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as Keep.
pose proof(proj1(relocation_heap z u _ _ _ _ _ hp top Frame X (Rz X RX)))as Ru.
rewrite(f_equal memory End:memory t=memory last),(proj2(Keep X Ru) base len Reg (conj JL BL) watch Cell).
rewrite(table_older_words _ _ _ _ Frame watch);[exact Wz|].
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & Msg & Fit & _).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold heap_ptr_at in Ptr,Old;rewrite Old in Ptr;injection Ptr as <-.
lia.
Qed.
End QbZa.

Module Qbrg.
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
Import QUj QaDa QfE Qas QkE QbbS Qal6 QaaD QbbT Qap QaT QcP Qab Qai QJ Qc9 QaRY QaZu QuX Qrl Qaa QN QG Qaz.
Import Qdu Qaw QaA Qjw Qc1 QbnK QPr QY QT QU QQ Qac Qag Qhq Quz Qam Qha Qar QaJ Qad Qbe QaS Qb2 Qau Qae.
Import QbZa ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep QaE QaQ.
Local Opaque evaluate guestAst guest_table.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem history_created_mark {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
created_key s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
forall X:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first X ->
forall ptr len a,X ptr len ->contained_word ptr len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply return_zero_state in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(heap_ptr_at s hp)in Ptr.
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:table_address stored=table_address row)
by(pose proof(proj2 Slot)as Stored;change(gas_cell s tx 56=panSem.Word(table_address stored))in Stored;
change(gas_cell s tx 56=panSem.Word(table_address row))in Cell;congruence).
rewrite Val in Slot.
destruct(returning_mark_read s mid 56 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Ce:gas_cell en tx 56=panSem.Word(table_address row))
by(change(gas_cell(state_frame en)tx 56=panSem.Word(table_address row));rewrite Entry;exact Cell).
pose proof(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)Ready)as LiveE.
pose proof(truncate_row_data s en hp row (f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(created_key_row en bs tx msg fence first addr created_row hp row
(created_key_keep s en bs tx msg fence first addr (preserve_reservations_frame s en _ _ _ _ _ Entry) Safe)
Member eq_refl Ce Pe (proj1 RowE))as Query.
intros X RX ptr0 len0 a Part InA.
pose proof(preserve_reservations_frame s en bs tx msg fence first Entry X RX)as RE.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations en bs tx msg fence first base X (proj1 LiveE) RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key en (table_address row) addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(resident_tx_tables en fin bs tx msg fence first created_row (table_address row) addr (n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(_ & W & _).
change(memory(state_frame mid)a=memory(state_frame s)a).
rewrite Exit,<-Entry.
exact(W ptr0 len0 a (or_intror Part) InA).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_creation_prelude (X:word 64->N->Prop) base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
runtime_tables_owning s bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory z watch=memory s watch.
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre RX Reg W JL BL WL WH.
destruct(dispatch_table_bounds input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_ & _ & Before & After & _).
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
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
pose proof(preserve_reservations_frame s a _ _ _ _ _ A X RX)as RA.
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd).
destruct(dispatch_table_bounds input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)
as(Order & Buf & _ & _ & Cap).
destruct Ta as(Live & Ix & Fields & Links).
destruct(proj2(history_covered_destroy_storage a b bs pl rows n bo arr tx log builder msg fence first ret
Ma Live Ix Fields Links Order Buf Before After Ja Cap Del) X RA)as(RB & Saved).
pose proof(preserve_reservations_frame b c _ _ _ _ _ B X RB)as RC.
pose proof(preserve_reservations_frame v e _ _ _ _ _ E X (Keep X RC))as RE.
rewrite(f_equal memory F:memory z=memory f).
rewrite(history_nonce_word X base len watch input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia) RE Reg W JL BL WL WH).
rewrite(f_equal memory E:memory e=memory v).
rewrite(history_created_mark c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark X RC base len watch Reg W).
rewrite(f_equal memory B:memory c=memory b),(Saved base len Reg (conj JL BL) watch W).
now rewrite(f_equal memory A:memory a=memory s).
Qed.
End Qbrg.

Module Qbt0.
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
Import Qjw QUj QaDb QOU QfE Qas QY Qhb QU Qal6 QaaD QaFX QUL QaT QZ Qaq Qak QaE QuN QNH QQ QaQc Qab Qai QNC QJ Qc9 Qac Qate Qaqk QaMR QafQ Qam0 Qa0T QaOu QuX Qaf8 Qrl QUO Qaa QN QpO QG Qany Qaz Qay.
Import Qbrg Qc1 QaQ Qam.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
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
End Qbt0.

Module Qbt1.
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
Import QYQ Qjw QUj Qave QaAn QasZ Qavf Q2V Qay5 Q8L QiY Qc1 QLQ QfE Qas QY Qhb QT Qah Qd7 QU QaaD Qc8 QdM Qor Qap QaT QZ QbM Qaq Qbg QaK Qak QaE QbS QQ QcP Qab Qai QPT Qaf QNC QJ Qc9 Qac Qate QafQ QaCz QuX QaCB QaCC QaCb QaCD Qaf8 Qrl QUO QEF Qaa QN QpO Qha QG Qany Qad Qbs QaS Qay.
Import QcqA Qcqz Qbt0 QaQ Qam0 Qam Qaz QOU.
Import Qae.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_frame_start)entry ->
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
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qc8.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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

Import QuN QUL QaOu.
Lemma history_creation_sc (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log buf msg fence first r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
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
End Qbt1.

Module Qc0E.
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
Import ListNotations.
Import Qaw QaUP Qcnq Qbc8 Qbqh Qcnr QbSe Qvb Qc1 Qbc9 Qim Qa7a Qa69 QE7 QacQ Qas QT QU QZM Qap QaT QaK Qak QaE Qi5 QNH QQ QcP Qab Qai QJ Qc9 Qg2 Qac QuX Qrl QEF Qpa Qaa QN Qke QG Qad.
Import QcJ Qcc.
Open Scope N_scope.
Import QaQ QJI QsN QadI Qboe.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem deploy_checks_word X watch main sys input ctxt s0 k (s t:S) sp key ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys deploy_checks s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first X ->tracked X bs watch ->
memory t watch=memory s watch.
Proof.
intros D start builder Sys Visit U P Run Low Sp Floor Sponge Key Bk Ix RX Track.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(f_equal(fun x:S=>memory x watch)Eq). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(table_resident_key_frame s x bs 72 20 key Ex Bk)as Bx.
pose proof(deploy_mark_indexes x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(lookup_indexes_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(create_root_nibble input ctxt s0 k a D Root)as(bs0 & nib & B & Nib & Bound).
pose proof(proj1 Iy)as(h2 & os & fs & warm2 & HH & Align & Hi & BT & TF & FM & MF & Fh & BG & _).
rewrite (f_equal globals Ea:globals a=globals y),BG in B;injection B as <-.
unfold heap_ptr_at in H,HH;rewrite H in HH;injection HH as <-.
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(join_reservations x bs tx msg fence first O X R (owning_state_frame s x _ _ _ _ _ X Ex RX))as Joined.
destruct(deploy_mark_layout x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)
ltac:(left;left;right;split;reflexivity) ltac:(left;right;split;reflexivity))as(Y & Keep).
assert(T:tracked Both bs watch).
{ destruct Track as(W & base & len & Reg & Cell);split;[exact W|exists base,len;exact(conj(or_intror Reg)Cell)]. }
pose proof(tracked_below y bs tx msg fence first Both hp watch Y H T)as Room.
pose proof(proj1 T)as WL.
rewrite (f_equal memory Et:memory t=memory b), <- (f_equal memory Ex:memory x=memory s), <- (Keep bs watch T), <- (f_equal memory Ea:memory a=memory y).
apply(witness_word_kept_sr a b watch q (proj1 Ma));[|exact Read].
exact(initialized_witness_word_sr input ctxt s0 k a b hp nib watch lower q D Root Ha Hi Room Nib ltac:(lia) ltac:(lia) U P Read ltac:(lia)).
Qed.
End Qc0E.

Module QbxE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qht QdZ Qbl QIc Qas QyP Qel QT Qo5 QaW QU QaoL Qaq QaI QaC Qb5 QRx QaE QTM QPL QbC QuT Qao7 Qom QuN Qzn QQ Qnb Qgc Qab Q6K Qan Qbt Qag Qam0 Qbaf Qbfj QaAq Qrl QUO QEF QjC QlY QN Qa7 Qxl Qad Qao Qau Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first watch:word 64).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Definition creation_watch (x:S):=Live x /\memory x watch=memory a watch.
Hypothesis Below:w2n watch+8<=scratchStart.

Lemma creation_watch_local (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
creation_watch x ->qbb o ev rec z ->creation_watch z.
Proof.
intros Fr Gap G D B Keep (L & Ix) Iz.
split;[exact(creation_live_local a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
rewrite <-Ix;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia].
Qed.

Lemma creation_watch_data (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->creation_watch x ->creation_watch z.
Proof.
intros Fr Gap E D B L.
exact(creation_watch_local x z Fr Gap (f_equal snd E:globals z=globals x) D B
(fun q _=>f_equal (fun m=>m q)(f_equal fst E:memory z=memory x)) L (qbb_data o x z ev rec E (proj1(proj1 L)))).
Qed.

Lemma creation_watch_store (x z:S) dst val r:
frame_record ev ->w2n rec+104<=w2n ev ->slot_write[64;72;184]dst val=true ->
creation_watch x ->evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->creation_watch z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
refine(creation_watch_local x z Fe Gap (proj2(store_keeps_bindings _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In refund_frame_fields]in In|-*;tauto.
Qed.

Lemma creation_watch_clear (x z:S) r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->creation_watch x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->creation_watch z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(retclear_light_r x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qau.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(creation_watch_local x y Fe Gap G D B _ L Iz) end.
intros q Free;apply Keep;intros i I;apply Free;cbn[refund_frame_fields List.In]in I|-*;tauto.
Qed.
Lemma creation_watch_gas root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
calls_here site f args ->preserves_invocation root h creation_watch site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->
forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[refund_frame_fields List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(charge_inv_q root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_watch_local x z Fr Gap
(charge_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ state_charge_leaves r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q (Free q H)).
- pose proof(credit_inv_light root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_watch_local x z Fr Gap
(credit_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ [strlit "min"] r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q (Free q H)).
Qed.

Lemma creation_watch_stack root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
stack_effect f=true ->calls_here site f args ->preserves_invocation root h creation_watch site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At (L & BundleX) Enter Run Flow.
split;[exact(creation_stack_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(stack_call_catalog_observation root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
rewrite <-BundleX;exact(Low watch Below).
Qed.
Lemma creation_checked_watch (s t:S) stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->creation_watch s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s creation_watch site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->creation_watch t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>creation_watch_data x z Fe Gap)as T.
refine(mapped_lexical_check stmt s creation_watch (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p)
(writes_or_reads(create_direct writers)) M (fun x z _=>T x z) _ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(creation_watch_clear x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(creation_watch_store x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_watch f Ar T M site args Here). }
unfold create_direct in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply lexical_invocation_from_reached.
exact(creation_watch_stack stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_watch _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply lexical_invocation_from_reached.
exact(creation_watch_gas stmt s site f args M Fe Gap (or_introl Cg) Here).
+ apply bool_decide_spec in Credit;apply lexical_invocation_from_reached.
exact(creation_watch_gas stmt s site f args M Fe Gap (or_intror Credit) Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End QbxE.

Module QboB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbdc QiY QaX8 Qbjh QaMN QaT QwW Qa6 Qaf7 QbAW QaxS QawH Qai Qbhh QbYH Qaa Q2C.
Import Qbl Qa0B QbbA QYc QLr Qbda Qa7b QaqZ QyP QY QT Qbof QaaO Qap QZ Qaq QbT QPS QbC Qayj Qs5 Qzn QQ Qea Qab Qan QJ Qbt QaBF QN QG Qad Qae QcEs Q7Y.
Import QbY9 Qamz QaQ Qam QaK.
Import lemmas.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Import Qax Qcd Qck QcK Qch Qdz.
Lemma creation_output_region (h en:S) second msg f args size b (hp:word 64):
mapped h ->receipt_root h msg ->output_callee f size b ->
reached (creation_prefix second) h(panLang.Call(Some(None,None))f args)en ->
heap_ptr_at en(heap_next hp size) ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n(msg+n2w 32)%w /\w2n(msg+n2w 32)%w+8<=w2n hp /\w2n msg+176<=w2n hp.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & R & Low) Kind Visit Ptr Top.
destruct R as(q & old & fresh & warm & P & _ & Cap & A & B & C & D & E & _).
assert(Init:pointer_property(above_floor(w2n msg+176+88))h)by(exists q;split;[exact P|lia]).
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

Lemma history_creation_pair (h:S) ev rec second msg watch:
receipt_root h msg ->w2n sponge_frontier<=w2n watch ->w2n watch+8<=w2n msg+176 ->
mapped h ->Scratch h ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_prefix second)h(launch_cell h ev rec watch 0).
Proof.
intros Root Floor EndWatch M Layout Fe Gap.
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
rewrite(proj1 WORD_ADD_0).
destruct(proj1 I)as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->.
destruct(creation_output_region h en second msg f args size b _ M Root Kind Visit Ptr Top)as(Lo & Hi & TopMsg).
exact(fresh_low _ _ _ _ Post _ Floor ltac:(lia)).
Qed.

Lemma history_creation_setup (owns:word 64->N->Prop) base len watch input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
QaMN.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
runtime_tables_owning e bs tx msg fence first owns ->owns base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_cell e ev rec watch 0 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed RX Owned Cell WL WH pre r Run Flow.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:receipt_root e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
pose proof RX as(hp0 & os & fs & ws & _ & _ & Max & _ & _ & _ & Mf & Fh & _).
change(w2n hp0<=scratchStart)in Max.
assert(Loc:launch_location ev watch 0)by(right;rewrite(proj1 WORD_ADD_0);lia).
refine(creation_prefix_cell watch 0 start e pre e d ev rec r Loc C Root M Fr Gap _
(history_creation_pair e ev rec d msg watch Msg ltac:(lia) WH M Scratch Fr Gap) (conj(proj1 Seed)eq_refl) Run Flow).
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
destruct(Pass owns RX)as(Y & Ry & Incl).
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
refine(proj1(receipt_lookup_packet_watch x watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ M At) Enter Body Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Addr _)).
split;[reflexivity|exists Y;split;[exact Ry|split;[exact WL|exists base,len;exact(conj(Incl base len Owned) Cell)]]].
Qed.
End QboB.

Module Qc0F.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QbP QanF Q98 QRO QaE0 QiY Qas QT Qm6 QaoL Qa54 Qpy Qap QaT QbM Qaq Qbu QaK Qak QaE Qi5 QbC QwW QQ Qa6 Qtl Qp3 Qab Qaf7 Qai Qan QJ Qc9 QaT4 Qam0 QarX QaOv QuX QlY Qpa Qaa QN Qa7 QG Qao.
Open Scope N_scope.
Import QbY9 Qamz QaQ Qam QbxE QboB.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_sender_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "get_account")args.
Proof.
intros Decl start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L & Seed) Enter Body Fl.
split;[exact(creation_sender_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_ & _ & _ & Index & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(proj1(receipt_lookup_packet_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P (reached_trans _ _ _ _ _ _ Site Rp) Lz Mx Enter Body Fl Floor Index
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Index)))) Addr _)).
split;[exact Seed|exists X;split;[exact(proj1(Pack X RA))|split;[exact WL|exists base,len;exact(conj Reg Word)]]].
Qed.

Lemma creation_watch_prefix (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch t.
Proof.
intros D start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(creation_checked_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct (proj1 L) as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(creation_sender_watch X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End Qc0F.

Module Qc0G.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiY Qb6 Qqo Qjr QyP Qm6 QaoL Qap QaT Qaq Qbu QaE Qa4 QIN QbC QaL QQ Qa6 Qab Qai Qan QJ Qc9 Qac Qag QaT4 Qc0F QaAq QlY QN QG QYm.
Open Scope N_scope.
Import QaQ Qam QbxE.

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first watch:word 64).
Hypothesis Below:w2n watch+8<=scratchStart.
Local Abbreviation Live:=(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch).

Lemma creation_watch_stage (en:S) p mark c yes b (s t:S) r arm:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
prefix_target mark [] p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->launch_flow v ->Live y) ->
checked_extra_effects reject_special(create_direct arm)yes=true ->
(forall u,reached gc_body en yes u ->forall site f args,arm f=true ->calls_here site f args ->
preserves_lexical_invocation yes u Live site f args) ->
reached gc_body en p s ->evaluate(p,s)=(r,t) ->finish_or_error r ->
Live t \/exists m last,reached gc_body en b m /\Live m /\evaluate(b,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached gc_body en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(mapped_preserved _ _ _ _ Exec Ms)as Mp.
refine(creation_watch_data a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre u Fr Gap
(eq_sym Data) _ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->launch_flow v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try (injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(creation_checked_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap Iu (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(creation_watch_data a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_watch_first_cut (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached gc_body h gc_rest1 m /\P m /\evaluate(gc_rest1,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ h t r
(fun _=>false) M Fr Gap C1 _ (proj1(proj2 creation_pointer_checks)) _ (reached_root _ _) Run Flow).
- intros y v;exact(creation_watch_prefix X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_watch_to_nonce (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->
forall site f args,create_reads f=true ->calls_here site f args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site f args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_watch_first_cut X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct creation_pointer_checks as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 gc_rest1,m)=(v,y) ->launch_flow v ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch y).
{ intros y v;exact(creation_checked_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below m y _ v create_reads
K (path_mapped _ _ _ _ M Visit) Fr Gap Im (Reads m Visit Im)). }
destruct(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ m last r
create_inc M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here)) Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(creation_watch_data a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End Qc0G.

Module Qc0H.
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
Import extra.
Import ListNotations.
Import Qaw QbP Q1W Qjw Qvb Qc1 Qago Qa9J QE7 Qas QY QT QU Qm6 QaFE Qbxc QavE Qtk Qaq Qbu QaE Qi5 QNH QwW QQ Qg0 QJI Qbz QlH Qan Qac QccG QblJ Qbxl QuX Qrl QlY QkA QN Qam Qar Qa7 QaJ Qad Qb2.
Open Scope N_scope.
Import QbxE QaQ.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_word (X:word 64->N->Prop) base len watch (s t:S) ev bs pl rows n bo arr tx log buf msg fence first ca:
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X ->X base len ->contained_word base len watch ->
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
memory t watch=memory s watch.
Proof.
intros builder RX Reg Cell M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
destruct(creation_setter_view s t ev (table_address r) ca M K Ev (conj D(eq_trans Link Slot)) Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en msg 152=Word(table_address r))by(rewrite(f_equal(fun x=>gas_cell x msg 152)Entry:gas_cell en msg 152=gas_cell s msg 152);exact Slot).
assert(H:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(truncate_row_data s en hp r (f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry) Row)as Re.
pose proof(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(created_access_key en bs tx msg fence first ca hp r Ce SlotE H (proj1 Re))as Query.
pose proof(join_reservations en bs tx msg fence first _ X Rm
(owning_state_frame s en _ _ _ _ _ X Entry RX))as Both.
destruct(resident_warm_owned en fin bs tx msg fence first r hp ca (n2w 1) rv
(fun b l=>message_table_regions bs pl rows n bo arr tx log builder fence first b l \/X b l)
ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) ltac:(left;right;auto)
Me Both (or_introl SlotE) Re H Query Tab Key V SetCall)as(_ & Keep & _).
rewrite (f_equal memory Exit:memory t=memory fin), <- (f_equal memory Entry:memory en=memory s).
exact(Keep base len watch (or_intror Reg) Cell).
Qed.

Lemma creation_warm_watch (X:word 64->N->Prop) base len watch (a e o s:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "warm_address")args.
Proof.
intros builder RA Reg Cell M Fr Gap Link Tr K Created Here x p ls rt r z Route (L & Seed) Enter Body Fl.
split;[exact(creation_warm_live a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix & Quiet & Words & Idx & Pack).
assert(E:x=s /\args=Q1W.warm_args).
{ change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(warm_address_no_evm(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(creation_warm_run s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
rewrite <-Seed, <- (f_equal memory Exit:memory t=memory z).
exact(creation_warm_word X base len watch s t ev bs pl rows n bo arr tx log buf msg fence first ca
(proj1(Pack X RA)) Reg Cell M Fr Ev Link Tr K Created Idx Run).
Qed.
End Qc0H.

Module QcFD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbP Qbl Q1W Qjw Qc1 QaL4 Qas QT QU Qm6 QaoL QaAp QaBd QaFE QavE Qpy Qtk Qap QaT Qaq Qbu Qak QaE Qi5 Qa4 QNH QwW QQ QcP Qab Qai QlH Qan QJ Qc9 Qac QaWL Qa2b Qc0G Qc0H Q9u QYd QuX QlY QkA Qaa QN QpO Qa7 QG.
Open Scope N_scope.
Import QaQ Qam QbxE.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Q36 QsN QJI.
Theorem created_alive_word input ctxt s0 k sys (en z:S) ret lower bs pl rows n bo arr tx log buf msg fence first target X watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
runtime_tables_owning en bs tx msg fence first X ->tracked X bs watch ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->memory z watch=memory en watch.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode RX Track Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(created_key_reads x bs tx msg fence first target
(created_key_keep en x _ _ _ _ _ _ (preserve_reservations_frame en x _ _ _ _ _ eq_refl) Mode)(proj2(proj2 I)))as(Kp & Kb).
pose proof(proj2(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_intror(conj Kp Kb)) eq_refl (proj1 I)
X (owning_state_frame en x _ _ _ _ _ X eq_refl RX))watch Track)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
exact(eq_trans (f_equal(fun g=>fst g watch)Data) Mid).
Qed.

Lemma creation_alive_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "is_account_alive")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle) Enter Body Fl.
split;[exact(creation_alive_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1W.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body). }
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
rewrite <-Bundle.
refine(created_alive_word input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca X watch
D Site Rp U P Lz Floor Index Addr Cx (owning_state_frame w en _ _ _ _ _ X eq_refl (proj1(Pack X RA))) _ Body).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_deploy_sites (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_named_reads m ev bs tx msg fence first ca ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->
forall site args,calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(creation_watch_to_nonce X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(named_reads_from_sender input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(creation_warm_watch X base len watch a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
RA Reg Cell Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End QcFD.

Module QbEV.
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
Import QbP QaNs QaP2 Q1W Qjw QaUP Qc1 Qas QT QU Qm6 QbqR QaSR QaAp QaBd QaFE QavE Qtk Qap QdR QaT Qaq Q33 Qbu QaK Qak QaE Qi5 Qa4 QNH QwW QQ QcP Qa6 QeT Qab Qai Qbz QlH Qaf Qan QJ Qc9 Qac Qc0E QsN QJI QaHy QbEI QbEK QcFD QarX QaOv QuX Qrl QbE QlY Qey Qpa QkA Qaa QN QpO Qa7 QG.
Import QcJ Qcc QZM.
Open Scope N_scope.
Import QaQ Qam QbxE.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_word X watch main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning en bs tx msg fence first X ->tracked X bs watch ->
memory z watch=memory en watch.
Proof.
intros D start builder Sys Sub U P Run Low Sp Floor Sponge Order Addr Created Ix RX Track.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(created_key_keep en e bs tx msg fence first target
(preserve_reservations_frame en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(creator_getter_cells input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P (lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl (or_intror CeKey) Sponge Order Get ltac:(lia))as(Pass & Im & Cells & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(lookup_indexes_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(created_key_keep e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(address_queries mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(get_account_returns_scratch e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(created_key_reads e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx & Bl).
pose proof(owning_state_frame en e _ _ _ _ _ X eq_refl RX)as RE.
pose proof(receipt_getter_packet (fun _ _=>False) input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie)as P1.
pose proof(history_getter_tracked input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie X RE watch Track)as Held.
rewrite (f_equal memory Frame:memory z=memory last).
refine(eq_trans _ Held).
exact(deploy_checks_word X watch main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Sys (reached_trans _ _ _ _ _ _ Sub Post) U P Tail ltac:(lia) Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx (owning_state_frame mid x _ _ _ _ _ X eq_refl (proj1(P1 X RE))) Track).
Qed.

Lemma creation_deploy_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle) Enter Body Fl.
split;[exact(creation_deploy_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1W.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Nw;exact K0).
assert(Aw:active_child w ev).
{ destruct(creation_setter_view s w ev (load_table(memory s)ev 168) ca M K0 Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals w=globals endw),
(htab_set_frame_keys en endw _ (proj1 Me) RunW _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(creation_key_after_alive input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P (reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M) Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(creation_gas_key q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
rewrite <-Bundle.
refine(deploy_word X watch frame_dispatch_call a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index (owning_state_frame x en _ _ _ _ _ X eq_refl (proj1(Pack X RA))) _).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.

Lemma watch_to_nonce_sites (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(watch_to_deploy_sites X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low (path_mapped _ _ _ _ M At) Fr Gap Seed Here).
Qed.
End QbEV.

Module Qc0I.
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
Import QbP Q98 Qjw QUj QiY Qc1 QfE Qas QT QU Qm6 Qan8 QaqC QaWJ QUL QaBd Qtk QaT Qaq Qbu QaE Qa4 QwW QQ QcP QeT Qab Qai Qan QJ Qc9 Qac QaB7 QbZa QJI Qa2c QbEV QaPl QuX QaND QlY Qaa QN Qha Qa7 QG Qaz.
Open Scope N_scope.
Import QaQ Qam QbxE.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_nonce_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
cbn[Q98.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:QiY.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qc1.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
End Qc0I.

Module Qbt2.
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
Import Qjw Q5O Qb6 Qqo Qas QyW Qjr QlG QlS Qti QT QU Qm6 QaoL Qan8 QUL QaEt Qkz Qav Qtk QaT Qaq Qbu Qak QaE Qa4 QIN QbC QaL QQ QeT Qab Qai QfH Qan QJ Qc9 Qac Qag Qa8C Qc0I QaWK QuX QlY Qaa QN QpO Qa7 QG Qaz QYm Qqg.
Open Scope N_scope.
Import QaQ Qam QbxE.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Lemma creation_child_watch watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n watch+8<=scratchStart ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
(Qav.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
End Qbt2.

Module Qbt3.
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
Import QacC Qjw Q8M QOU QiY QUC Qayi Q5O Qas QY QU Qm6 QaE5 Qan8 Qbhf Q17 Qiy Qtk QaT Qcq Qak QFt QaE Qa4 Qlo QWo QbC QuN QNH QKd QQ QcQ Qab Qai Qct QJ Qac Qag QaLv QaOy Qam0 Qakf Qbt1 Qbt2 QatV Qhf Qaa QaQ QN Qam QG Qaz Q2C Qay.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
assert(F:state_frame post=state_frame mid)by exact(Q17.frame_set_var mid _ val _).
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
rewrite(QFt.started_skip post w ret Hs Tail);reflexivity.
* discriminate E.
Qed.
End Qbt3.

Module QbTt.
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
Import QiY Qas QY QT Qav Qiy Qtk Qap QaT Qjf Qcq Qak QaE Qa4 Qavc QbT QNH QKd Qs5 QQ QcQ QJI Qab Qai Qct QJ Qac Qag QaZs Qakf QaRW Qbt3 QboB Qbb3 Qhf Qaa QaQ QN Qam QpO QG Qaz Q2C Qgo Qxt QaS Qay.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QbTt.

Module Qag1.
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
Import QUi QUZ QmQ Qgu QT Q2f Qav QaT Qbf Qaq Qjf Qak QAR QQ QiR QaN Q6Z QbxD QaeN Qnh Qhu QtQ Qha QaF QbD Qay.
Import Qaw Qit QQJ QiY Qim Qas Qd5 Qde Qdm Qiy QbF Qdl QaK Qcq Qtm QbA QaR QcQ QsZ QxZ Qai Qer QFz Qct QJ Qac Qag Qv8 Qii Qa7n Qabn Qr1 QtJ QoC QmD QUD QtK QMx Qqi QpP Qqa Qrz Qdw Qhg Qaa QN Qam Qar QG Qaz Qad QQ2 Qdp Qae.
Import Qae2 QbTt Qyz QsF Qayl Qakf QzQ QY Qtk Q2C QdR.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma history_creation_ready input ctxt s0 k (head a b:state 64 HostMemory.HostMemory) Live lower (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start (lower+1) ->saved_pair_words QG.entry_call start (lower+1) ->
reached QG.entry_call start driver head ->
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
unpaired_releases_from QG.entry_call start (lower+1) ->saved_pair_words QG.entry_call start (lower+1) ->
reached QG.entry_call start driver head ->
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a (lower+1) M (Qav.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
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
End Qag1.

Module Qah6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QbYj QqJ Q2B QbG QT QbX Qp7 Qap QaK Qak QaO QbS QVs QaL QQ QbAt QaR QdF Qab Qai QckL QfA Qaf QJ QaY Qew Qb6w Qdx Qcn QeB Qaa QN QG Qaz QSY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_system_meter input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell launch launched child head tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out(function_body guestFn_process_unchecked_system_transaction)sys ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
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
End Qah6.

Module QabR.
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
Import alignment.
Import QIJ Qb0 QT QbX Qai QJ Qew Qaa QN QG Qkm.
Import words.
Import Q08 Q5f Qnv Qou.
Import Qkm QakR QaaY QqI.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qbr Qe7 QG Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH Qbc Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp.
Import QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qay Qgs Qgp Qgq Qfr QaA Qej.
Import Qgt Qgj Qc0 Qf0 QcW.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC.
Import Qgy Qb3.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import QeG.
Import QbX Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import Qq4 QqR Qsq Qb7.
Import QZA QZu QfF Qtb.
Import QZ6 QL6 QGP QKn QLA QvX QcZ.
Import Qk0 QFG Q9U Q2M Qso QmM QuQ.
Import QaaX Q07 QeO Qet Qpb QIE.
Import Qsd QZp QAf Qh7 Qd2 QGO Qfa Qbz.
Import QQn.
Import Qaau QiQ QtW Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW QaK.
Import Q68.
Import Qajo Qaj8 QgD Qcq.
Import Q8j Qaa9 Qab3 QdP QO2 Qd7.
Import QajJ.
Import QaiP.
Import Qaav.
Import Qalk.
Import QHh Qct.
Import QajK Qnc.
Import Qaj9.
Import Qaq QRZ.
Import Qaez.

Import QFa Q3k.

Import Qmn Qajd QSI Qcn Qjr Q2K QfA QVs.
Import QakO.
Import QsR Qajt Qld QbM QbS.
Import QakV QCs.
Import QakW Qkp.
Import Qaei.
Import option.
Import QaF QaN QgH QmY Qcy.
Import QaG QbK Qbo.
Import Q8k Qco Qbn Q42 QSA QbX QdK Qas Qh5 Qey QpB.
Import QoF.
Import Q0N Q7m Qac9.
Import Qaes Qxr Qcg.
Import Qaej.
Import Qa7 QaI QgT QhJ Q9l QaC.
Import asm.
Import list.
Import alist.
Import Qdo Qc8 QdM Qvp Qjt Qee Qlt QfD Qs2 Qff Qsf QVi.
Import QaaZ Qeh.
Import Qb2 Qd4 Qh6 Qhw Qtk Q15.
Import Q6R Qaek Q1w.

Import Q5W.
Import Qahc.
Import Qr0 Qrw.
Import Qakq.
Import Q1C.
Import QbY QeV.
Import Qcl.
Import QgN QeW.
Import QkT.
Import QaM QbD Qa8 Qfi QgQ Qls Qm5 Qa9 Qnf.
Import Qlc Qdk Qh0 Qdf.
Import QcD Qk7 Qja QeY.
Import Qn9.
Import Qeg.
Import QajY.
Import Qajl Qoi Qga.
Import QOg.

Import Qos Qdg QeP.
Import Q7K.

Import QaB QbQ QaU QfP Qci QgX.
Import QnO.
Import Qkr Qio.
Import Qgg QTh.
Import QTp Qce.
Import Qeo Qeu.
Import QwP Qcu.
Import QadF.
Import Qvi QVj Qwo QSN Qjl QyM Qex.
Import Qhe.
Import QbE Qi7 QdR.
Import Qako.
Import Qfv.
Import Qbs Qp4.
Import Q1S Q9j.

Import QvM.
Import Q6S.
Import Qqp.
Import Qfn QHz.
Import QPV QdD Qgw.
Import QoU.
Import Qve Qnv.
Import Qahy QajX QsL.
Import Qalf QajG QOO QO3.
Import QNf QX6.
Import Qpo.
Import Qc5 Q8h.

Import Qafr.
Import QAM QUV.
Import QER Qaef.
Import QhW.
Import QaiL Qou.
Import QakX QJr Qajn Qall Qalm Qaln QFS.
Import QsX QhR.
Import Qsi QrM Qnl QkX.
Import QJx Qcc QhX Qhc.
Import QKm.
Import QXQ.
Import Q78.
Import Qafb.
Import QEB QaZ Qnk.
Import QIX QahR Qahx.
Import Qf3 QGH QfH.
Import Qot.
Import ffi.
Import QiO.
Import QAr Qaeq.
Import QajI.
Import Q9S QcB QKs Qaa7.
Import Qe8.
Import Qacu.
Import QabI.
Import QadW.
Import Qtn QqC.
Import QahS Q4s.
Import Qajb Qaey QIT.
Import Qw8 QaaI QlB Qagy.
Import Qid QjE.
Import Qajm.
Import QakN QWl.
Import Qale.
Import QXL.
Import QeU Qk5 QgW QbP QdT QbW.

Import Qho QjL Qiw Qip.
Import Qkx Qhm Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE.
Import Qg8 QeC.
Import Qkh.
Import Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 QdV Qll QjI Qji.
Import Ql6 QlZ.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QjY Qmj.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qij QbT Qis Qkt.
Import Qjh Qjs.
Import QhN QcC Qcv.
Import Qe6 QgY.
Import Qm8 Ql0 QnN.
Import QrF QhO Qf2 QuY Qn8.
Import QmT.
Import QqV QrX.

Import Qj6 Qc2 Qes.
Import QEQ Qzq QiV QpG.
Import QGj QDj Qv5.
Import QFV QFp Qko.
Import QGa.

Import QiX.
Import Qwa.
Import QXZ.
Import QfS Qdj.
Import Qjd.

Import QjF Qj7 Qj8 QhE Qe9 QcF QcV.
Import QjG Qg9 Qie.
Import Qft.
Import Qg5 QeQ.
Import Qj9 Qg4.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei.
Import QcT Qdt.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb.


Import Qnm.
Import QAe.
Import QE6.
Import Qiq Qe4 Qfk Qic.
Import QajZ QakL.
Import QakM.

Import QaO QLB QFD.
Import Qaw QkM QmB QhU Qas QY QHG QGP QbX QbH Qax Qbg QaE QI5 QCx Qc9 Qkf QanT Qew QanH QL6 Qam Qar QkW Qaz QKn QLA Qbk QbV Qxr Qdo.
Import Qcx.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdc.
Import Qac.
Import Qcb.
Import QaS.
Import Qbd.
Import QbN.
Import Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7.
Import QfF Qtb.
Import QvX QcZ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import Qbp QU.
Import Qa0.

Import Qbq.
Import QiX Qaz.
Import QcZ.
Import Qhp QcB.
Import QbN Qcb QaY Qwa QqR.
Import Qb7.
Import QfF.
Import QoA.
Import Qbx.
Import QlX.
Import Qys Qhy.
Import QaO QLB QanU QakE.
Import Qaba Q1I QalJ QaoD.
Import Qaw QkF QkM QhU QxF QY QiQ Qsd Qbg QAE QaD QQ QaR Qd2 Qet Qk0 Qab Qbz Qh7 Qfa QJ Qac Qag QW2 Q4B Qco QeO Qaa QN Qad Qbk Qdo.
Import Base.
Import Qav Q4B QarW QhK.
Import QkM Qb6 QxF Qas Qjr QY QiQ Qap Qbg QAE QaL Qvi Qa6 QRZ Qet Qk0 Qaf Qc9 QeO Qar Qaz Qbs Qae.
Import QU QaC Qaj QaI QaN QaF QgK QtW Qca Qbz QaY QW2 Qbk QgN Qd2 Qsd Qh7 QgT QSI QasC Qasi Qasj Qatf.
Import Qaw QkF QhU QT QZ QbM QaK Qak Qmn QbS QVs QQ QaR QuC Qab Qai QasA QfA QXO QJ Qac QapS Qco Qapx Qcn Qaa QN QG Qjt Qad Qdo.
Import HostMemory.
Import pan_commonProps.
Import QkF QhU QEf Q2B Qas QY Qdl QaK QaE Qa6 QdF QfA Qkf QpP Qas2 Qco QeB Q4c.
Import Qbx QgN Qey Qas1 QasD.
Import QJ Qaf Qax Qan QbY Qcn QaR QeV Qao Qag.
Import QU9 Qaua QO9.
Import QXQ QLB.
Import Q1C QRi.
Import Qcw Qcx Qby Qde Qil QbL Qac QiB QN Qam Qar Qad QbV.
Import Qmf QoX QHl Qaw QdE QjS QIJ QJm Qew QG Qc4 Qev Qaa Qai Qkm QcR QahX Qdc Qah QbX QT Qb0 QIK.
Import Ql2 QKp QJ7 Qdq Qbj Qdo.
Import QlR QDn QIW Qpi QhT QQ QhY.
Import Qj1 Qlg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).



 
 
Lemma low_cache_layout (s:S)bo arr pl rows n bs cell dir:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->
(forall w q,live_cache s w q ->forall c k,instance_segments q c k ->w2n c+k<=w2n arr+128) ->
builder_cache_layout s dir.
Proof.
intros(_ & _ & Index & hp & tab & ps & rs & zs & buf & floor & D & _ & Floor & Range & _) Name Low.
destruct Index as(h & log & b0 & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ix & _ & Above & Ready & _).
pose proof D as(P & Tab & _ & _ & _ & Lists).
rewrite Name in Tab;injection Tab as <-.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
split.
- exists hp,ps,rs,zs,r;refine(conj D(conj Ix(conj Ready _))).
intros w q Live b len Read c k Seg;right;pose proof(Low w q Live c k Seg).
destruct Read as[Q|I].
+ pose proof(catalog_read_piece_floor s hp dir _ _ _ floor Lists Floor b len Q);lia.
+ pose proof(instance_span s hp r b len Ready I);lia.
- exists hp,ps,rs,zs;split;[exact D|].
intros w q Live c k Seg ad j b len R Z;right;pose proof(Low w q Live c k Seg).
pose proof(proj2(proj2 Floor)ad j b len R Z);lia.
Qed.

 
Theorem beacon_entry_reads input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->lower<=clock first ->
forall dir,FLOOKUP(globals first)(strlit "bal_accounts")=Some(ValWord dir) ->
builder_cache_layout first dir.
Proof.
intros D start U P B First Frame Time dir Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(timed_beacon_witness_catalog input ctxt s0 k b first lower D B First Time U P)
as(bo & arr & pl & rows & n & bs & cell & _ & _ & _ & _ & Cat).
pose proof(proj1(proj1 Cat))as Bs.
destruct(placed_cache_at_beacon input ctxt s0 k first lower D(reached_trans _ _ _ _ _ _ B First)Time U P)
as(b0 & hp & ws & bs0 & bo0 & item & At0 & _ & H & Hi & Bs0 & Early & Work & Cache & _).
pose proof(unique_beacon_call_state start b b0(proj1 M)B At0)as <-.
rewrite Bs in Bs0;injection Bs0 as <-.
apply(builder_layout_same b first dir Frame).
refine(low_cache_layout b bo arr pl rows n bs cell dir Cat _ _).
{ change(FLOOKUP(globals(state_frame first))(strlit "bal_accounts")=Some(ValWord dir))in Name;rewrite Frame in Name;exact Name. }
assert(Low:w2n bs<=w2n arr+128).
{ pose proof Cat as(_ & _ & _ & h & tab & ps & rs & zs & buf & floor & _ & _ & _ & _ & _ & Key & _).
destruct(initialized_first_system_tables input ctxt s0 k first lower D(reached_trans _ _ _ _ _ _ B First)Time U P)
as(b2 & f2 & bo2 & B2 & R2 & _ & (bs2 & _ & _ & _ & _ & _ & Bs2 & _ & _ & Lo & _) & _).
pose proof(unique_beacon_call_state start b b2(proj1 M)B B2)as <-.
pose proof(reached_keeps_key _ _(proj1 Qdc.block_pointer_after_init)beacon_call_site b _ f2
(proj1(path_mapped _ _ _ _ M B))ltac:(vm_compute;reflexivity)R2)as(_ & Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as <-;lia. }
intros w q (h & P1 & _ & _ & _ & W & (_ & Ptr) & _ & _ & R) c k0 Seg.
destruct Cache as(W0 & (_ & Ptr0) & _ & _ & R0).
rewrite W0 in W;injection W as <-.
assert(Eq:q=item).
{ refine(reusable_address_unique b h hp q item(fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ R0) _).
rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;pose proof(Early c k0 Seg);lia.
Qed.

Corollary beacon_entry_seed input ctxt s0 k b first lower dir:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->lower<=clock first ->
FLOOKUP(globals first)(strlit "bal_accounts")=Some(ValWord dir) ->
history_read_seed first (bounded_reads (outside_cache first)).
Proof.
intros D start U P B First Frame Time Name.
destruct(beacon_entry_reads input ctxt s0 k b first lower D U P B First Frame Time dir Name)as(R & Z).
exact(cache_area_seed first dir R Z).
Qed.
End QabR.

Module Q7h.
Import QpE QaA QOk QdR QaK Qbz QbE Qbx Quz QzQ Qar Qc7 QhI Qad Qb2.
Import QkH Q4O QJb QOh Qel Qm6 Qpy Qcj Qak Qmg Qi5 QbC QqL Qea QhL Qg2 QpO Qae.
Import Q0k Q6C Qsl Qy0 Qaz Qa6.
Import QsE QWq QN3 QXy QRN QhS QiD Qap Qkp QaT Qqn QcP QcQ QbO Qai Qaa QG QhV Qug.
Import QWp Qtm.
Import Q1J BBCopy Qcq QgD QaR.
Import QdZ Qbl QiK Qpu Qas QT QU Qaq Qa4 Qom QuN QV7 QgM Qzn QGn QQ QYO QSj QjA Qab QhH QtG QJ Qac Qag QjC QN Qao.
Import QMj QY QZ.
Import Parameters.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdZ Qpu Qnc Qas Qel QY QT QU Qpy QdR QZ Qaq Qcj Qak Qmg Qi5 Qa4 QbC QMV Q6m Qom QuN Qs5 QwW QgM QQ QcP Qea Qab Qai QJ QhL Qg2 Qbx Qaa QaH QzQ QN QpO Qar QG Qb2 Qae.
Import Qac QOh QVA Qlo QkH Qh3.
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
Import Qmi Qpu Qdm QaT Qaq QaK Qcq Qak Qom QgM QQ QcP QbO QjA Qab QxZ Qai QJ Qaa QN Q0F QEg QG.
Import QOh QWq QWz QMj QMV Q1M QSa.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma meter_untouched ev i:frame_record ev ->i=32 \/i=64 \/i=192 \/i=112 ->operand_untouched ev (ev+n2w i)%w.
Proof.
intros(_ & Hi & _)I;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=240 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.

Lemma light_pop_meter {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell t ev i=gas_cell s ev i)) \/
exists u last,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell u ev i=gas_cell s ev i) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell z ev i=gas_cell s ev i).
{ intros i I; pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)).
exact(meter_untouched ev i Fr I). }
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(stack_inv_q body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(qbb_frame o z t ev rec Ft Iz)|intros i I;unfold gas_cell;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(qbb_frame o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma light_mask_meter {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell u ev i=gas_cell s ev i) /\
has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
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
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell z ev i=gas_cell s ev i).
{ intros i I; apply Mem;left;pose proof(proj2(meter_untouched ev i Fr I));lia. }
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

Lemma light_access_meter {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell t ev i=gas_cell s ev i)) \/
exists u last w,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell u ev i=gas_cell s ev i) /\
locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(light_bal_inv_data o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell z ev i=gas_cell s ev i).
{ intros i I; refine(reader_invocation body start (fun u=>gas_cell u ev i=gas_cell s ev i)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold gas_cell;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(proj1(proj2(light_bal_inv_frame o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|intros i I;unfold gas_cell;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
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

Lemma light_warm_above {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:
mapped s ->light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "c")c ->evaluate(bal_warm,s)=(None,t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct N as(Fr & _).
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
intros cell HiCell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z).
exact(warm_after_above en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.

Theorem light_tail_metered input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function metered_call 3)T=true ->
reached QG.entry_call start fb h ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
len_aligned h ev ->metered_stack h t ev rec.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:metered_stack h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(light_pop_meter _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & K)|(u1 & l1 & S1 & M1 & B1 & K1 & R1 & F1)].
{ exact(metered_fields h h t ev rec Mh (proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(metered_data h l1 t ev rec (f_equal (@memory_globals _) F1)).
pose proof(metered_fields h h u1 ev rec Mh (proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(light_mask_meter _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & K2 & A2 & _ & R2 & F2).
apply(metered_data h l2 l1 ev rec (f_equal (@memory_globals _) F2)).
pose proof(metered_fields h u1 u2 ev rec G1 (proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(light_access_meter _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & K)|(u3 & l3 & c & S3 & M3 & B3 & K3 & Loc3 & R3 & F3)].
{ exact(metered_fields h u2 l2 ev rec G2 (proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(metered_data h l3 l2 ev rec (f_equal (@memory_globals _) F3)).
pose proof(metered_fields h u2 u3 ev rec G2 (proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Fee:checked_effects(effect_function metered_call 2)bal_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)bal_charge=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(metered_chain h u3 l3 ev rec G3 (metered_phrase bal_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1 G3) E Lf)). }
destruct(stack_target_qbb u3 u4 h ev rec bal_charge 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & _).
pose proof(metered_chain h u3 u4 ev rec G3 (metered_phrase bal_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1 G3) E Logic.I))as G4.
pose proof(indexed_stack_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(light_bal_warm_step u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & _).
pose proof(light_warm_above u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:metered_stack h u5 ev rec).
{ apply(metered_fields h u4 u5 ev rec G4 (proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n heap_limit)with scratchStart;lia. }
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
apply(metered_data h last l3 ev rec (f_equal (@memory_globals _)Ft)).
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
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:metered_stack h z ev rec).
{ apply(metered_fields h en z ev rec (metered_data h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold gas_cell.
exact(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia) ltac:(rewrite Slot by exact I;lia) U P Body ltac:(lia)). }
pose proof(metered_data h z u6 ev rec eq_refl Z)as G6.
exact(metered_chain h u6 last ev rec G6 (metered_phrase T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.

Theorem light_account_metered (op:account_operation) input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->(op=ReadBalance \/op=ReadHash) ->
eval s frame_opcode_fetch=Some(ValWord(account_opcode op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->frame_record ev ->w2n rec+104<=w2n ev ->
account_head s ev rec ->len_aligned s ev ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap Head Al.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
split.
{ destruct Which as[->| ->].
- exact(proj1(light_account_dispatch input ctxt s0 k lower s t ev rec 49 D U P Root(or_introl eq_refl)Fetch Run Low St Pb Fr Gap Head)).
- exact(proj1(light_account_dispatch input ctxt s0 k lower s t ev rec 63 D U P Root(or_intror eq_refl)Fetch Run Low St Pb Fr Gap Head)). }
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & LF & LH).
assert(Route:exists cost,dispatch_route (account_opcode op) dispatcher=Some(cost,Some(nullary_leaf(account_name op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP guest_table(account_name op)=Some([],(function_body(account_handler op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(local_nullary_body _ _ s t _ _ _ Route Fn (reached_root _ _) Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(account_opcode op))))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(account_opcode op))=(r,z) ->finish_or_error r ->metered_stack s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(account_opcode op)) z _ _ _
(fun x=>metered_stack s x ev rec) r Route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq C;exact(metered_data s x y ev rec Eq C).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)).
destruct Which as[->| ->].
+ exact(light_tail_metered input ctxt s0 k _ bal_tail h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape (proj1 account_tail_meter_checks) Site Bh U P Body Flow Time Al).
+ exact(light_tail_metered input ctxt s0 k _ Qpu.hash_tail h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape (proj2 account_tail_meter_checks) Site Bh U P Body Flow Time Al). }
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap Action Run)as((_ & A) & B).
exact(conj A B).
Qed.
End Q7h.

Module QGs.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QT QGe QSZ.
Import QC8.
Import QTD Qy1.
Import QBn.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaR QJ QbF.
Import Qbf.
Import Parameters.
Import SourceSemantics.
Import QbO.

Import QbF.
Import Qx6 Qcq Qay Qdv Qeq Qaa.
Import QFo QEO Qmi QtC Qef QaK Qdm Qqd QfD QY QaT QZ Qac Qab.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 QdF Qfm QaF QaN QbA QcY Qaj QrS Qkp Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM Qak Qav QQ Qai QEu Qgu BBCopy.
Import Qy1 QC8 QBn QqJ Qs3.
Import SourceSemantics Parameters.
Import Qs7.
Import QmQ QC8 QzD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition range_debit_on (start:state 64 HostMemory.HostMemory) lower
(Kind:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=
forall head x y,reached QG.entry_call start driver head ->
Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->past_meter head (clock y) ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
Kind(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Definition range_writer v (s t:state 64 HostMemory.HostMemory) j:=
~cleanup_step s t j /\exists pc(b:word 8),w2n b=v /\
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b.

Theorem range_debits_by_case start lower:
range_debit_on start lower(fun s t j=>cleanup_step s t j) ->
(forall v,List.In v packet_writers ->range_debit_on start lower(range_writer v)) ->
range_debits start lower.
Proof.
intros Clean Writers head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Pending.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)].
- exact(Clean head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Done).
- apply(Writers(w2n b)In head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work).
split;[exact NC|exists pc,b;auto 8].
Qed.
End QGs.

Module Q1p.
Import QpE Q25 Qxq Qahe Qaiv Qs6 Que Q5l Qnz Qih Qmg QKc QUe QKS Qt6 Qpg QpQ QNG Q4v QY9 Qhf Qux QaiZ QbD QhV QFe Qbs.
Import QeM QgO QdL QeX QqF QLG Qcm QrP.
Import Qhk Qlh.
Import QJh Q0D QeR.
Import QlY QuT.
Import Qr7 QMo QKJ QB3 QQf Qlp QaE QiL Qas QaD.
Import QKj Q4d Q3n QHw Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0.
Import Qci QaL Q4x Qc8.
Import QYz Q1F Ql8 QjD QaM QYy Qut.
Import QhJ QhQ.
Import Qco ProtectedGlobal.
Import QeH Qff.
Import QiA QiG Qeg.
Import Qel Qa6.
Import Qee Qjn.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH QaW Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 Qne QlQ QiK QoM QoL QeT Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qc7 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 Qnn Qbo Qdy QoD.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx QeM.
Import Q3z Q0E.
Import Q2c QiZ QGY QlY.
Import QLG Qnw.

Import Q4Q QKL QH0 QJP QrP QH6.


Import QJl QNo QxW QAl Ql8 QjD QnI QsO Qnz Qt9 Qwu QmE Qct Ql5 Qci QgD.
Import Qmc Qce QbW.
Import QLU QUY QzB.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import finite_map alist.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz QCu QB1 Qmo QDs.
Import QkZ Qsx QuK QlM.
Import QDR.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qhl QcS QlH.

Import QbT QlM.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qlu Qg0.
Import QF8 QBx QFB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL.
Import QEM.
Import QCz QiM.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QGc QiL.
Import Qr7 QMo QZY QKR QKJ Qbt.
Import QdM QeR QJh.
Import Qbk.
Import Qgc QBf Qwz QiG.
Import QXP.
Import QiA Qg1 QB3.
Import Qeg.
Import Qb5 Qdd QhJ QhQ.


Import Qfo Qi9 QaW QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L QgE QE2 Q6Q.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QoM QoL QeT Qay Qat Qbq Qpe Qmb Qlk Qol QeK QhF Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU Qnn Qdy QoD QkS Qtu QtB QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Qrh QmE Qa7 Q7N ProtectedGlobal.
Import QaG.
Import QR8 QDP.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.
Import QD3 Qef QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ.
Import QtP.
Import Qax QKG QeV.
Import QLh Qgh Qvk.

Import QAs QdL QeX Qdj.

Import QeP Qdg Qoh Qav.



Import Q2h QMg Qbg QI7.
Import QDT QYb QZj Q86 Q5M Q9J.
Import QTq Q9K QaY.
Import Q8t Q8K QUY.
Import QXd QxG QcZ QbH QGb QG6 Qah Qcm QqB.
Import QLf QxL Q67 QjJ.

Import Qtc.

Import QpT.

Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW.
Import QrW Qhb.
Import QzA QG5 QbM.

Import Ql8 Qc6 Qbo QbK Qno.
Import QxJ.
Import Qkd QLg Qw0.
Import Qaaw QrR QbS.
Import Qau QeN QaB QbQ Qee QgU QmZ Qec Qmq Qux.
Import Qmz.
Import QGy QaZ Qa0 Qqb QG8 Qur Qpj QjH QDw.
Import QRr Qjj.
Import Qnb.
Import Qqr QxC.
Import Qaf Qaac QsO.
Import QaaQ QJj QSk Qdl Qbs QbD QaM QaC Qnj Qt9 QjD.
Import Qc8 QuM QcX QVz Qrm Qod Qa1.
Import Q4i QwM Qd7 Q3N QuZ QV0 Qeq QdF Qi2 QK7.
Import Qm9 QIs QlA Qr8 QmQ Qgu QAz QAv Qfm Qbf QbF QcY Qaj Qvf Qb1 QbA QiR QaN Qer QwJ Qra QNQ Qv7 QaF QvH QyZ Qqx Qs7.
Import QNy.
Import Qnh QmD Qdm.
Import QpE QaA QOk QdR QaK Qbz QbE Qbx Quz QzQ Qar Qc7 QhI Qad Qb2.
Import QkH Q4O QJb QOh Qel Qm6 Qpy Qcj Qak Qmg Qi5 QbC QqL Qea QhL Qg2 QpO Qae.
Import Q0k Q6C Qsl Qy0 Qaz Qa6.
Import QsE QWq QN3 QXy QRN QhS QiD Qap Qkp QaT Qqn QcP QcQ QbO Qai Qaa QG QhV Qug.
Import QWp Qtm.
Import Q1J BBCopy Qcq QgD QaR.
Import QdZ Qbl QiK Qpu Qas QT QU Qaq Qa4 Qom QuN QV7 QgM Qzn QGn QQ QYO QSj QjA Qab QhH QtG QJ Qac Qag QjC QN Qao.
Import QMj QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdZ Qpu Qnc Qas Qel QY QT QU Qpy QdR QZ Qaq Qcj Qak Qmg Qi5 Qa4 QbC QMV Q6m Qom QuN Qs5 QwW QgM QQ QcP Qea Qab Qai QJ QhL Qg2 Qbx Qaa QaH QzQ QN QpO Qar QG Qb2 Qae.
Import Qac QOh QVA Qlo QkH Qh3.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qmi Qpu Qdm QaT Qaq QaK Qcq Qak Qom QgM QQ QcP QbO QjA Qab QxZ Qai QJ Qaa QN Q0F QEg QG.
Import QOh QWq QWz QMj QMV Q1M QSa.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QT QGe QSZ.
Import QC8.
Import QTD Qy1.
Import QBn.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaR QJ QbF.
Import Qbf.
Import Parameters.
Import SourceSemantics.
Import QbO.

Import QbF.
Import Qx6 Qcq Qay Qdv Qeq Qaa.
Import QFo QEO Qmi QtC Qef QaK Qdm Qqd QfD QY QaT QZ Qac Qab.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 QdF Qfm QaF QaN QbA QcY Qaj QrS Qkp Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM Qak Qav QQ Qai QEu Qgu BBCopy.
Import Qy1 QC8 QBn QqJ Qs3.
Import SourceSemantics Parameters.
Import Qs7.
Import QmQ QC8.
Import Qsz BBPc Q6E Q6Y QI3 QrD QIo QMu QZN QwJ Qer QyZ QIQ Qqx Qnh QGe QsF QSa QMV QWz Q7h.
Import Qai1.
Import QGs QzD.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 



 
Lemma paid_log {F}(s:state 64 F) parent P:
frame_record parent ->owned_merge_log s parent P ->owned_merge_log s parent(paid_slots parent).
Proof.
intros(_ & Roof & _)(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Below & _).
change(w2n parent+280<=2965299200)in Roof.
exists l,data,count,cap;repeat(split;[assumption|]).
intros a A Cell.
assert(High:w2n parent<=w2n a)
by(destruct A as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct Cell as[(i & I & ->)|Span];[|lia].
rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
Qed.

Lemma returned_merge_debit {F}(s t:state 64 F) parent child hp P:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->has_word s(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->owned_merge_log s parent P ->repayment_union_sites s(paid_slots parent) ->
evaluate(incorporate_success_call,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Gap Ev Ch Hp Hi Log Union Run.
pose proof Fr as(Low & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Where:forall a,paid_slots parent a ->w2n parent<=w2n a /\w2n a<>w2n parent+96).
{ intros a [->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(paid_scratch_merge s t parent child hp M Fr Gap Ev Ch Hp Hi _ (or_introl eq_refl) _ (paid_log s parent P Fr Log) Union Run).
- intros a A;right;specialize(Where a A);lia.
- intros a A Eq;specialize(Where a A);subst a.
rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Q1p.

Module Q2E.
Import Qacx QakK Q1V QOy QSk QSv.
Import QOw Qabt QMr.
Import QJl QzB QLU QKL QxW QAl Qrh QnI QsO Qt9 Qwu QmE Qct Ql5 QgD.
Import QNo Qgh Q23 QAs QNO Qb2 Qar Qia.
Import Qqo QrG.
Import QpE Q25 Qxq Qahe Qaiv Qs6 Que Q5l Qnz Qih Qmg QKc QUe QKS Qt6 Qpg QpQ QNG Q4v QY9 Qhf Qux QaiZ QbD QhV QFe Qbs.
Import QeM QgO QdL QeX QqF QLG Qcm QrP.
Import Qhk Qlh.
Import QJh Q0D QeR.
Import QlY QuT.
Import Qr7 QMo QKJ QB3 QQf Qlp QaE QiL Qas QaD.
Import QKj Q4d Q3n QHw Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0.
Import Qci QaL Q4x Qc8.
Import QYz Q1F Ql8 QjD QaM QYy Qut.
Import QhJ QhQ.
Import Qco ProtectedGlobal.
Import QeH Qff.
Import QiA QiG Qeg.
Import Qel Qa6.
Import Qee Qjn.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH QaW Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 Qne QlQ QiK QoM QoL QeT Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qc7 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 Qnn Qbo Qdy QoD.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx QeM.
Import Q3z Q0E.
Import Q2c QiZ QGY QlY.
Import QLG Qnw.

Import Q4Q QKL QH0 QJP QrP QH6.


Import QJl QNo QxW QAl Ql8 QjD QnI QsO Qnz Qt9 Qwu QmE Qct Ql5 Qci QgD.
Import Qmc Qce QbW.
Import QLU QUY QzB.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import finite_map alist.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz QCu QB1 Qmo QDs.
Import QkZ Qsx QuK QlM.
Import QDR.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qhl QcS QlH.

Import QbT QlM.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qlu Qg0.
Import QF8 QBx QFB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL.
Import QEM.
Import QCz QiM.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QGc QiL.
Import Qr7 QMo QZY QKR QKJ Qbt.
Import QdM QeR QJh.
Import Qbk.
Import Qgc QBf Qwz QiG.
Import QXP.
Import QiA Qg1 QB3.
Import Qeg.
Import Qb5 Qdd QhJ QhQ.


Import Qfo Qi9 QaW QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L QgE QE2 Q6Q.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QoM QoL QeT Qay Qat Qbq Qpe Qmb Qlk Qol QeK QhF Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU Qnn Qdy QoD QkS Qtu QtB QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Qrh QmE Qa7 Q7N ProtectedGlobal.
Import QaG.
Import QR8 QDP.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.
Import QD3 Qef QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ.
Import QtP.
Import Qax QKG QeV.
Import QLh Qgh Qvk.

Import QAs QdL QeX Qdj.

Import QeP Qdg Qoh Qav.



Import Q2h QMg Qbg QI7.
Import QDT QYb QZj Q86 Q5M Q9J.
Import QTq Q9K QaY.
Import Q8t Q8K QUY.
Import QXd QxG QcZ QbH QGb QG6 Qah Qcm QqB.
Import QLf QxL Q67 QjJ.

Import Qtc.

Import QpT.

Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW.
Import QrW Qhb.
Import QzA QG5 QbM.

Import Ql8 Qc6 Qbo QbK Qno.
Import QxJ.
Import Qkd QLg Qw0.
Import Qaaw QrR QbS.
Import Qau QeN QaB QbQ Qee QgU QmZ Qec Qmq Qux.
Import Qmz.
Import QGy QaZ Qa0 Qqb QG8 Qur Qpj QjH QDw.
Import QRr Qjj.
Import Qnb.
Import Qqr QxC.
Import Qaf Qaac QsO.
Import QaaQ QJj QSk Qdl Qbs QbD QaM QaC Qnj Qt9 QjD.
Import Qc8 QuM QcX QVz Qrm Qod Qa1.
Import Q4i QwM Qd7 Q3N QuZ QV0 Qeq QdF Qi2 QK7.
Import Qm9 QIs QlA Qr8 QmQ Qgu QAz QAv Qfm Qbf QbF QcY Qaj Qvf Qb1 QbA QiR QaN Qer QwJ Qra QNQ Qv7 QaF QvH QyZ Qqx Qs7.
Import QNy.
Import Qnh QmD Qdm.
Import QpE QaA QOk QdR QaK Qbz QbE Qbx Quz QzQ Qar Qc7 QhI Qad Qb2.
Import QkH Q4O QJb QOh Qel Qm6 Qpy Qcj Qak Qmg Qi5 QbC QqL Qea QhL Qg2 QpO Qae.
Import Q0k Q6C Qsl Qy0 Qaz Qa6.
Import QsE QWq QN3 QXy QRN QhS QiD Qap Qkp QaT Qqn QcP QcQ QbO Qai Qaa QG QhV Qug.
Import QWp Qtm.
Import Q1J BBCopy Qcq QgD QaR.
Import QdZ Qbl QiK Qpu Qas QT QU Qaq Qa4 Qom QuN QV7 QgM Qzn QGn QQ QYO QSj QjA Qab QhH QtG QJ Qac Qag QjC QN Qao.
Import QMj QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdZ Qpu Qnc Qas Qel QY QT QU Qpy QdR QZ Qaq Qcj Qak Qmg Qi5 Qa4 QbC QMV Q6m Qom QuN Qs5 QwW QgM QQ QcP Qea Qab Qai QJ QhL Qg2 Qbx Qaa QaH QzQ QN QpO Qar QG Qb2 Qae.
Import Qac QOh QVA Qlo QkH Qh3.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qmi Qpu Qdm QaT Qaq QaK Qcq Qak Qom QgM QQ QcP QbO QjA Qab QxZ Qai QJ Qaa QN Q0F QEg QG.
Import QOh QWq QWz QMj QMV Q1M QSa.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QT QGe QSZ.
Import QC8.
Import QTD Qy1.
Import QBn.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaR QJ QbF.
Import Qbf.
Import Parameters.
Import SourceSemantics.
Import QbO.

Import QbF.
Import Qx6 Qcq Qay Qdv Qeq Qaa.
Import QFo QEO Qmi QtC Qef QaK Qdm Qqd QfD QY QaT QZ Qac Qab.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 QdF Qfm QaF QaN QbA QcY Qaj QrS Qkp Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM Qak Qav QQ Qai QEu Qgu BBCopy.
Import Qy1 QC8 QBn QqJ Qs3.
Import SourceSemantics Parameters.
Import Qs7.
Import QmQ QC8.
Import Qsz BBPc Q6E Q6Y QI3 QrD QIo QMu QZN QwJ Qer QyZ QIQ Qqx Qnh QGe QsF QSa QMV QWz Q7h.
Import Qai1.
Import QGs QzD.
Import Q1p.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 
Lemma rollback_ready_cells {F}(s t:state 64 F) child p:
mapped s ->has_word s(strlit "child")child ->frame_record child ->frame_record p ->w2n child<=w2n p ->
rollback_ready s child ->evaluate(rollback_child_call,s)=(None,t) ->
forall i,i<=280 ->gas_cell t p i=gas_cell s p i.
Proof.
intros M Ch Fc Fp Le Ready E i Small.
destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct Ready as[(A & B)|(hp & a & b & (Ac & St & A20 & S52 & AR & SR & Away & _) & Floor)].
- destruct(unchanged_child_rollback_call s t child k M Ch A B E W)as(_ & Mem & _).
unfold gas_cell;apply Mem.
- pose proof Fc as(_ & RoofC & _);change(w2n child+280<=2965299200)in RoofC.
destruct(changed_rollback_call s t child hp a b k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)
Ac St A20 S52 AR SR Away E W)as(_ & _ & _ & Write).
unfold gas_cell;apply Write;intros[In|In];
[apply(truncate_cells_below s hp a AR)in In|apply(truncate_cells_below s hp b SR)in In];
rewrite(frame_offset p i Fp Small)in In;lia.
Qed.

 
Lemma returned_data_cells {F}(s t:state 64 F) parent hp ew:
mapped s ->active_child s parent ->frame_record parent ->gas_cell s parent 216=panSem.Word(n2w 0) ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(message_set_retdata,s)=(None,t) ->
forall i,i<=280 ->~List.In i [144;152;216] ->gas_cell t parent i=gas_cell s parent i.
Proof.
intros M Ev Fr R216 Hp Hpl Emp E i Small Out.
assert(Away:forall j,List.In j [144;152;216] ->(parent+n2w i)%w<>(parent+n2w j)%w).
{ intros j J;apply field_apart;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
unfold gas_cell.
destruct(returned_message_retdata_length s t M E)as(nv & N & Bound).
destruct(decide(nv=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t parent ew(proj1 M) N Ev Emp E)as(_ & Keep);exact(Keep _ Away).
- pose proof Fr as(Low & Roof & _);change(w2n parent+280<=2965299200)in Roof.
pose proof(retdata_parent_read s parent 216(n2w 0) M Fr Ev ltac:(cbn;auto) R216)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n nv).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n nv)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n nv),Z;reflexivity|lia]. }
assert(Fit:w2n nv+32<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(fresh_message_retdata s t parent hp nv(n2w 0)(proj1 M) Ev Hp ltac:(change(w2n heap_limit)with scratchStart;lia)
ltac:(change(w2n heap_limit)with scratchStart;lia) ltac:(change(dimword 64)with 18446744073709551616;lia) N Cap Pos Fit E)
as(_ & Span & _ & _ & _ & Keep).
apply Keep;[right;rewrite(frame_offset parent i Fr Small);change(w2n heap_limit)with scratchStart in Span;lia|exact Away].
Qed.
End Q2E.

Module QalP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah Qcm Qbt QeR Q4J Qax Qa4 QbC Qag Qac QJ Qaf QG QQ QN QT Qaa Qan QdM Qao QbO QU Qab QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qadq Qp0 QcX QjH Qbf.
Import Qaeg Q96 QacO QjD Qa0 QqF Ql8 QbJ QY QaB Qbs Ql5 QaT QcY Qaj.
Import asm.
Import lemmas.
Import QaN6 QFD QI7 Qaq Qq3.
Local Definition size_checked_tail:=match function_body guestFn_create_finish with
|Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Local Definition install_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "stored_code") &&bool_decide(f=strlit "alloc")
|_=>false end.
Local Definition install_edges:=[seq_second;binding_tail;seq_second;seq_second].
Local Example size_route:unique_route install_edges install_mark size_checked_tail creation_install_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem deposit_install_size {F}(start c:state 64 F):
code start=guest_table ->reached QG.entry_call start creation_install_tail c ->
exists n,has_word c(strlit "n")n /\w2n n<=65536.
Proof.
intros C At;destruct(recover_route _ _ _ _ start c size_route C At)
as(x & Hit & q1 & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & d & [= <-] & E3 & q4 & e & [= <-] & E4 & _ & ->).
destruct(seq_child_cases _ _ _ _ _ E1)as[(Bad & _)|(_ & Gate)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E3)as[(Bad & _)|(_ & Reg)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Bank)];[discriminate Bad|].
rewrite evaluate_eqn in Gate;cbn [evaluate_body eval]in Gate.
destruct(FLOOKUP(locals x)(strlit "n"))as[[[n]| |]|]eqn:Nx;try discriminate Gate.
cbn [ValWord word_cmp]in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 65536:word 64))with 65536 in Gate.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
{ cbn iota in Gate;rewrite(evaluate_eqn(Raise _ _))in Gate;cbn[evaluate_body eval]in Gate;destruct(FLOOKUP _ _)in Gate;try destruct(_ && _)%bool in Gate;discriminate Gate. }
cbn iota in Gate;rewrite(evaluate_eqn panLang.Skip)in Gate;injection Gate as <-.
exists n;split;[|exact Small].
unfold has_word;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Bank I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Reg I)end.
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ Hit).
destruct(binding_child_cases _ _ _ _ _ _ _ _ E2)as[(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
- exfalso;pose proof(entry_body_differs _ _ _ _ _ _ Cx Entry)as Wrong;vm_compute in Wrong;discriminate.
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx.
Qed.
End QalP.

Module Qamm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QZ Qaq Qae Qbk Qad QJ QQ QG QN QT Qbo QvJ Qns Qzu.
Import Qbbu QacU QI7 QHC Qbt Qag Qbl Qa4 Qbc5 Qab Qaa Qb5 QbC QJf ProtectedGlobal QgK QaW QdM.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Local Definition deposit_leaf (p:prog 64):=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc") &&bool_decide(p=creation_install_tail)|_=>false end
|| arithmetic_read_only (arithmetic_reader 5) p.
Local Definition deposit_fn f:=fee_entry f || arithmetic_reader 5 f.
Local Example deposit_checked:QeR.invariant_check deposit_leaf deposit_fn body=true.
Proof. vm_compute;match goal with |-context[?d (?l = ?r)]=>destruct(d(l=r));[reflexivity|congruence]end. Qed.
Local Example install_keeps_ev:call_global_check(strlit "ev")(enabled deposit_ev_names)creation_install_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
End Qamm.

Module QalQ.
Import Qacx QakK Q1V QOy QSk QSv.
Import QOw Qabt QMr.
Import QJl QzB QLU QKL QxW QAl Qrh QnI QsO Qt9 Qwu QmE Qct Ql5 QgD.
Import QNo Qgh Q23 QAs QNO Qb2 Qar Qia.
Import Qqo QrG.
Import QpE Q25 Qxq Qahe Qaiv Qs6 Que Q5l Qnz Qih Qmg QKc QUe QKS Qt6 Qpg QpQ QNG Q4v QY9 Qhf Qux QaiZ QbD QhV QFe Qbs.
Import QeM QgO QdL QeX QqF QLG Qcm QrP.
Import Qhk Qlh.
Import QJh Q0D QeR.
Import QlY QuT.
Import Qr7 QMo QKJ QB3 QQf Qlp QaE QiL Qas QaD.
Import QKj Q4d Q3n QHw Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0.
Import Qci QaL Q4x Qc8.
Import QYz Q1F Ql8 QjD QaM QYy Qut.
Import QhJ QhQ.
Import Qco ProtectedGlobal.
Import QeH Qff.
Import QiA QiG Qeg.
Import Qel Qa6.
Import Qee Qjn.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH QaW Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 Qne QlQ QiK QoM QoL QeT Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qc7 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 Qnn Qbo Qdy QoD.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx QeM.
Import Q3z Q0E.
Import Q2c QiZ QGY QlY.
Import QLG Qnw.

Import Q4Q QKL QH0 QJP QrP QH6.


Import QJl QNo QxW QAl Ql8 QjD QnI QsO Qnz Qt9 Qwu QmE Qct Ql5 Qci QgD.
Import Qmc Qce QbW.
Import QLU QUY QzB.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import finite_map alist.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz QCu QB1 Qmo QDs.
Import QkZ Qsx QuK QlM.
Import QDR.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qhl QcS QlH.

Import QbT QlM.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qlu Qg0.
Import QF8 QBx QFB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL.
Import QEM.
Import QCz QiM.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QGc QiL.
Import Qr7 QMo QZY QKR QKJ Qbt.
Import QdM QeR QJh.
Import Qbk.
Import Qgc QBf Qwz QiG.
Import QXP.
Import QiA Qg1 QB3.
Import Qeg.
Import Qb5 Qdd QhJ QhQ.


Import Qfo Qi9 QaW QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L QgE QE2 Q6Q.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QoM QoL QeT Qay Qat Qbq Qpe Qmb Qlk Qol QeK QhF Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU Qnn Qdy QoD QkS Qtu QtB QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Qrh QmE Qa7 Q7N ProtectedGlobal.
Import QaG.
Import QR8 QDP.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.
Import QD3 Qef QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ.
Import QtP.
Import Qax QKG QeV.
Import QLh Qgh Qvk.

Import QAs QdL QeX Qdj.

Import QeP Qdg Qoh Qav.



Import Q2h QMg Qbg QI7.
Import QDT QYb QZj Q86 Q5M Q9J.
Import QTq Q9K QaY.
Import Q8t Q8K QUY.
Import QXd QxG QcZ QbH QGb QG6 Qah Qcm QqB.
Import QLf QxL Q67 QjJ.

Import Qtc.

Import QpT.

Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW.
Import QrW Qhb.
Import QzA QG5 QbM.

Import Ql8 Qc6 Qbo QbK Qno.
Import QxJ.
Import Qkd QLg Qw0.
Import Qaaw QrR QbS.
Import Qau QeN QaB QbQ Qee QgU QmZ Qec Qmq Qux.
Import Qmz.
Import QGy QaZ Qa0 Qqb QG8 Qur Qpj QjH QDw.
Import QRr Qjj.
Import Qnb.
Import Qqr QxC.
Import Qaf Qaac QsO.
Import QaaQ QJj QSk Qdl Qbs QbD QaM QaC Qnj Qt9 QjD.
Import Qc8 QuM QcX QVz Qrm Qod Qa1.
Import Q4i QwM Qd7 Q3N QuZ QV0 Qeq QdF Qi2 QK7.
Import Qm9 QIs QlA Qr8 QmQ Qgu QAz QAv Qfm Qbf QbF QcY Qaj Qvf Qb1 QbA QiR QaN Qer QwJ Qra QNQ Qv7 QaF QvH QyZ Qqx Qs7.
Import QNy.
Import Qnh QmD Qdm.
Import QpE QaA QOk QdR QaK Qbz QbE Qbx Quz QzQ Qar Qc7 QhI Qad Qb2.
Import QkH Q4O QJb QOh Qel Qm6 Qpy Qcj Qak Qmg Qi5 QbC QqL Qea QhL Qg2 QpO Qae.
Import Q0k Q6C Qsl Qy0 Qaz Qa6.
Import QsE QWq QN3 QXy QRN QhS QiD Qap Qkp QaT Qqn QcP QcQ QbO Qai Qaa QG QhV Qug.
Import QWp Qtm.
Import Q1J BBCopy Qcq QgD QaR.
Import QdZ Qbl QiK Qpu Qas QT QU Qaq Qa4 Qom QuN QV7 QgM Qzn QGn QQ QYO QSj QjA Qab QhH QtG QJ Qac Qag QjC QN Qao.
Import QMj QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdZ Qnc Qel Qpy QdR Qcj Qmg Qi5 Qa4 QbC Q6m QuN Qs5 QwW Qea QhL Qg2 Qbx QaH QzQ QpO Qar Qb2 Qae.
Import QVA QkH Qh3.
Import Qpu Qaq Qom QgM QcP QxZ Q0F QEg.
Import QOh QWq QMj Q1M.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QT QSZ.

Import QTD.

Import QU.
Import Qas.
Import QG QN QaR QJ.
Import Qbf.
Import QbO.

Import QbF.
Import Qx6 Qcq Qay Qdv Qeq Qaa.
Import QFo QEO Qmi QtC Qef QaK Qdm Qqd QfD QY QaT QZ Qac Qab.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QbD QIH QjA QPZ QzI Qb1 QdF Qfm QaF QaN QbA QcY Qaj QrS Qkp Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM Qak Qav QQ Qai QEu Qgu BBCopy.
Import Qy1 QBn QqJ Qs3.
Import Qs7.
Import QmQ QC8.
Import Qsz BBPc Q6E Q6Y QI3 QrD QIo QMu QZN QwJ Qer QyZ QIQ Qqx Qnh QGe QsF QSa QMV QWz Q7h.
Import Qai1.
Import QGs QzD.
Import Q1p.
Import Parameters.
Import SourceSemantics.
Import QdZ Qg1 Qrh Qa4 Qa1 QSk QsO Qeg QdP QJ Qtr Qaf4 QiA.
Import QagY Qp5 Qai1 Q5C Q25 QNj Qnz Qih QNG Qct Qhf Q1V QacV.
Import Qakd Qake Q5D Qakc Q1L Q7x Qas Qc5 QAJ QY QT Qt9 QQP QU Qwu QZ Qaq QaK Qcq Qmg Qp9 QQ QnI QaN QN QaF QbD QhV QFe QQk QLN.
Import Qb2 QwC QKc Qgh Qac.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qai1 Qake Q1L Q7x Q25 Qas QY Qt9 QU Qwu Qrh Qnz Qaq Qih Qmg QKc QQ QsO Qagg QNG Qhf QN QhV Q1V.
Import Qalq QacV QNj QbD.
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
Import QAJ QY QT QU QZ Qaq QaK QQ QnI QN QbD QhV QA2 Qa8.
Import asm.
Import alignment.
Import Q1p Q2E.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition return_ready (s:S) parent prev:=
startup_stack s parent prev /\return_bank s parent prev /\gas_cell s parent 216=panSem.Word(n2w 0) /\
exists hp,heap_ptr_at s hp /\w2n hp<=scratchStart.

Lemma return_ready_move (s t:S) parent prev:
keys_kept s t ->(forall i,List.In i [8;16;216;232] ->gas_cell t parent i=gas_cell s parent i) ->
(exists hp,heap_ptr_at t hp /\w2n hp<=scratchStart) ->return_ready s parent prev ->return_ready t parent prev.
Proof.
intros K Cells Heap((Ev & Cur & (ew & Emp) & (base & sp & cap & fp & top & B & H & C & Size & Lim & Low & Gap & T & Fp & Rest)) & Bank & Zero & _).
split;[split;[exact(kept_active s t parent K Ev)|split;[|split]]|split;[|split;[rewrite Cells by(cbn;tauto);exact Zero|exact Heap]]].
- rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur.
- exists ew;exact(kept_empty s t ew K Emp).
- exists base,sp,cap,fp,top;rewrite !Cells by(cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto)).
exact(conj B(conj H(conj C(conj Size(conj Lim(conj Low(conj Gap(conj T(conj Fp Rest))))))))).
- refine(return_bank_frame s t parent prev _ Bank).
intros i I;apply Cells;cbn in I|-*;tauto.
Qed.

Lemma push_cells (s t:S) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->return_bank s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall i,i<=280 ->i<>16 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest)
(Fit & Side) Width Run Flow i Small Other.
unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold gas_cell;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ unfold outside_interval;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq).
unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.

Lemma discard_push_cells (s t:S)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->return_bank s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i<=280 ->i<>16 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_cells en z ev rec _ M Fr Ev Stack Bank Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_cells en z ev rec _ M Fr Ev Stack Bank Width Body eq_refl).
Qed.

Theorem result_cells (s t:S) p parent prev r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record parent ->return_ready s parent prev ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i<=280 ->~List.In i [16;144;152;216] ->gas_cell t parent i=gas_cell s parent i.
Proof.
intros Q M Fr Ready Run Flow i Small Out.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & Data & Push).
pose proof Ready as((Ev & Cur & (ew & Emp) & Stack) & Bank & Zero & (hp & Hp & Hi)).
pose proof(returned_data_cells s u parent hp ew M Ev Fr Zero Hp Hi Emp Data)as Keep.
pose proof(pre_keys message_set_retdata s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
assert(Su:startup_stack u parent prev /\return_bank u parent prev).
{ split.
- split;[exact(kept_active s u parent K Ev)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(kept_empty s u ew K Emp)|]]].
destruct Stack as(base & sp & cap & fp & top & Rest);exists base,sp,cap,fp,top.
rewrite !Keep by(first[lia|cbn;lia]).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest.
- refine(return_bank_frame s u parent prev _ Bank).
intros j J;apply Keep;cbn in J|-*;lia. }
transitivity(gas_cell u parent i);[|apply Keep;[exact Small|cbn in Out|-*;tauto]].
pose proof(mapped_preserved _ _ _ _ Data M)as Mu.
destruct Q as[->| ->];
[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
exact(discard_push_cells u t _ parent prev r Mu Fr (proj1 Su)(proj2 Su) Push Flow i Small (fun Eq=>Out(or_introl(eq_sym Eq)))).
Qed.

Lemma spendable_cells {F}(s t:state 64 F) p:
(forall i,List.In i [64;192] ->gas_cell t p i=gas_cell s p i) ->spendable t p=spendable s p.
Proof. intro H;unfold spendable,cell_nat;rewrite !H by(cbn;tauto);reflexivity. Qed.

Theorem failed_arm_debit (s t:S) child parent prev r:
mapped s ->has_word s(strlit "child")child ->frame_record child ->frame_record parent ->w2n child+280<=w2n parent ->
return_ready s parent prev ->rollback_ready s child ->
evaluate(failed_message_arm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
spendable t parent<=spendable s parent+spendable s child /\
forall i,List.In i [24;32;40] ->gas_cell t parent i=gas_cell s parent i.
Proof.
intros M Ch Fc Fr Gap Ready Roll Run Flow;rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Back & After).
pose proof(mapped_preserved _ _ _ _ Back M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(rollback_ready_cells s a child parent M Ch Fc Fr ltac:(lia) Roll Back)as KeepP.
pose proof(rollback_ready_cells s a child child M Ch Fc Fc ltac:(lia) Roll Back)as KeepC.
pose proof(pre_keys rollback_child_call s a None(proj1 M)ltac:(cbn;tauto)Back)as Ka.
pose proof(pre_keys failed_accounting a c None(proj1 Ma)ltac:(cbn;tauto)Account)as Kc.
pose proof(proj1(proj1 Ready))as Act.
pose proof(kept_active s a parent Ka Act)as Aa.
assert(KeepA:forall i,i<=280 ->~List.In i accounting_slots ->gas_cell c parent i=gas_cell a parent i).
{ intros i Small Out;unfold gas_cell;apply(failed_accounting_frame a c parent None(proj1 Ma)Aa Account).
intros j J;apply field_apart;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
assert(Rc:return_ready c parent prev).
{ refine(return_ready_move s c parent prev(keys_trans s a c Ka Kc)_ _ Ready).
- intros i I;rewrite KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
- destruct Ready as(_ & _ & _ & (hp & Hp & Hi));exists hp;split;[|exact Hi].
unfold heap_ptr_at in *;rewrite(fail_heap failed_accounting a c None(proj1 Ma)(or_intror eq_refl)Account),
(fail_heap rollback_child_call s a None(proj1 M)(or_introl eq_refl)Back);exact Hp. }
pose proof(result_cells c t failed_message_result parent prev r (or_introl eq_refl) Mc Fr Rc End Flow)as KeepT.
assert(Na:has_word a(strlit "child")child).
{ assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s a _ _ (Var Local(strlit "child")) child _ Fn Ch Back)as(ret & last & Body & ->);exact Ch. }
split.
- pose proof(failed_repayment_meter a b c parent child Ma Fr Aa Na Gap Merge Refund)as H.
rewrite(spendable_cells s a parent)in H by(intros i I;apply KeepP;cbn in I;lia).
rewrite(spendable_cells s a child)in H by(intros i I;apply KeepC;cbn in I;lia).
rewrite(spendable_cells c t parent)by(intros i I;apply KeepT;cbn in I|-*;lia);exact H.
- intros i I;rewrite KeepT,KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
Qed.

 
Definition merge_ready (s:S) parent P:=
owned_merge_log s parent P /\repayment_union_sites s(paid_slots parent) /\
forall a,evaluate(incorporate_success_call,s)=(None,a) ->
parent_fields s a parent /\exists hp,heap_ptr_at a hp /\w2n hp<=scratchStart.

Lemma merged_parent (s c:S) child parent prev P:
mapped s ->has_word s(strlit "child")child ->frame_record parent ->w2n child+280<=w2n parent ->
return_ready s parent prev ->merge_ready s parent P ->evaluate(incorporate_success_call,s)=(None,c) ->
mapped c /\return_ready c parent prev /\spendable c parent<=spendable s parent+spendable s child /\
forall i,List.In i [24;32;40] ->gas_cell c parent i=gas_cell s parent i.
Proof.
intros M Ch Fr Gap Ready(Log & Union & Fields)Run.
destruct(Fields c Run)as(Keep & Heap).
pose proof Ready as((Act & _) & _ & _ & (hp & Hp & Hi)).
split;[exact(mapped_preserved _ _ _ _ Run M)|split;[|split]].
- refine(return_ready_move s c parent prev(pre_keys incorporate_success_call s c None(proj1 M)ltac:(cbn;tauto)Run)_ Heap Ready).
intros i I;apply Keep;unfold success_parent_fields;cbn in I|-*;tauto.
- exact(returned_merge_debit s c parent child hp P M Fr Gap Act Ch Hp Hi Log Union Run).
- intros i I;apply Keep;unfold success_parent_fields;cbn in I|-*;tauto.
Qed.

Theorem returned_arm_debit (s t:S) child parent prev P r:
mapped s ->has_word s(strlit "child")child ->frame_record parent ->w2n child+280<=w2n parent ->
return_ready s parent prev ->merge_ready s parent P ->
evaluate(returned_message_arm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
spendable t parent<=spendable s parent+spendable s child /\
forall i,List.In i [24;32;40] ->gas_cell t parent i=gas_cell s parent i.
Proof.
intros M Ch Fr Gap Ready Site Run Flow;unfold returned_message_arm in Run.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(c & Merge & Tail).
destruct(merged_parent s c child parent prev P M Ch Fr Gap Ready Site Merge)as(Mc & Rc & Pay & Buf).
pose proof(result_cells c t cleanup_result parent prev r (or_intror eq_refl) Mc Fr Rc Tail Flow)as Keep.
split.
- rewrite(spendable_cells c t parent)by(intros i I;apply Keep;cbn in I|-*;lia);exact Pay.
- intros i I;rewrite Keep by(cbn in I|-*;lia);exact(Buf i I).
Qed.
End QalQ.

Module QamA.
Import QpE Q25 Qxq Qahe Qaiv Qs6 Que Q5l Qnz Qih Qmg QKc QUe QKS Qt6 Qpg QpQ QNG Q4v QY9 Qhf Qux QaiZ QbD QhV QFe Qbs.
Import QeM QgO QdL QeX QqF QLG Qcm QrP.
Import Qhk Qlh.
Import QJh Q0D QeR QG.
Import QlY QuT.
Import Qr7 QMo QKJ QB3 QQf Qlp QaE QiL Qas QaD.
Import QKj Q4d Q3n QHw Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0.
Import Qci QaL Q4x Qc8.
Import QYz Q1F Ql8 QjD QaM QYy Qut.
Import QT QN QU QbO Qdd QhJ Qaq QaK QhQ QaR Qbf QJ Qac.
Import Qaw Qco QQ ProtectedGlobal.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qea Qel Qa6 Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 Qne QlQ QiK QoM QoL QeT Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaA Qnn Qbo Qdy QoD.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx QeM.
Import Q3z Q0E.
Import Q2c QiZ QGY QlY.
Import QLG Qnw.

Import Q4Q QKL QH0 QJP QrP QH6.


Import QJl QNo QxW QAl Ql8 QjD QnI QsO Qnz Qt9 Qwu QmE Qct Ql5 Qci QgD.
Import Qmc Qce QbW.
Import QLU QUY QzB.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import finite_map alist.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz QCu QB1 Qmo QDs.
Import QkZ Qsx QuK QlM.
Import QDR.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qhl QcS QlH.

Import QbT QlM.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qgh Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qlu Qg0.
Import QF8 QBx QFB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL.
Import QEM.
Import QCz QiM QaH.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QGc QiL.
Import Qr7 QMo QZY QKR QKJ Qbt.
Import QdM QeR QJh.
Import Qbk.
Import Qgc QBf Qwz QiG.
Import QXP.
Import QiA Qg1 QB3.
Import Qeg.
Import Qb5 Qdd QhJ QhQ.


Import Qfo Qi9 QaW QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L QgE QE2 Q6Q.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QoM QoL QeT Qay Qat Qbq Qpe Qmb Qlk Qol QeK QhF Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU Qnn Qdy QoD QkS Qtu QtB QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Qrh QmE Qa7 Q7N ProtectedGlobal.
Import QaG.
Import QR8 QDP.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.
Import Q8t Q8K QUY.
Import QXd QxG QcZ QbH QGb QG6 Qah Qcm QqB.
Import QLf QxL Q67 QjJ.

Import Qtc.

Import QpT.

Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW.
Import QrW Qhb.
Import QzA QG5 QbM.

Import Ql8 Qc6 Qbo QbK Qno.
Import QxJ.
Import Qkd QLg Qw0.
Import Qaaw QrR QbS.
Import Qau QeN QaB QbQ Qee QgU QmZ Qec Qmq Qux.
Import Qmz.
Import QGy QaZ Qa0 Qqb QG8 Qur Qpj QjH QDw.
Import QRr Qjj.
Import Qnb.
Import Qqr QxC.
Import Qaf Qaac QsO.
Import QaaQ QJj QSk Qdl Qbs QbD QaM QaC Qnj Qt9 QjD.
Import Qc8 QuM QcX QVz Qrm Qod Qa1.
Import Q4i QwM Qd7 Q3N QuZ QV0 Qeq QdF Qi2 QK7.
Import Qm9 QIs QlA Qr8 QmQ Qgu QAz QAv Qfm Qbf QbF QcY Qaj Qvf Qb1 QbA QiR QaN Qer QwJ Qra QNQ Qv7 QaF QvH QyZ Qqx Qs7.
Import QNy.
Import Qnh QmD Qdm.
Import QpE QaA QOk QdR QaK Qbz QbE Qbx Quz QzQ Qar Qc7 QhI Qad Qb2.
Import QkH Q4O QJb QOh Qel Qm6 Qpy Qcj Qak Qmg Qi5 QbC QqL Qea QhL Qg2 QpO Qae.
Import Q0k Q6C Qsl Qy0 Qaz Qa6.
Import QsE QWq QN3 QXy QRN QhS QiD Qap Qkp QaT Qqn QcP QcQ QbO Qai Qaa QG QhV Qug.
Import QWp Qtm.
Import Q1J BBCopy Qcq QgD QaR.
Import QdZ Qbl QiK Qpu Qas QT QU Qaq Qa4 Qom QuN QV7 QgM Qzn QGn QQ QYO QSj QjA Qab QhH QtG QJ Qac Qag QjC QN Qao.
Import QMj QY QZ.
Import Base.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdZ Qnc Qel Qpy QdR Qcj Qmg Qi5 Qa4 QbC Q6m QuN Qs5 QwW Qea QhL Qg2 Qbx QaH QzQ QpO Qar Qb2 Qae.
Import QVA QkH Qh3.
Import Qpu Qom QgM QcP QxZ Q0F QEg.
Import QOh QWq QMj Q1M.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QSZ.

Import QTD.


Import Qas.
Import QG QaR.
Import Qbf.
Import QbO.

Import QbF.
Import Qx6 Qcq Qay Qdv Qeq Qaa.
Import QFo QEO Qmi QtC Qef Qdm Qqd QfD QaT QZ Qac.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QIH QjA QPZ QzI Qb1 QdF Qfm QaF QaN QbA QcY Qaj QrS Qkp Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM Qak Qav Qai QEu Qgu BBCopy.
Import Qy1 QBn QqJ Qs3.
Import Qs7.
Import QmQ QC8.
Import Qsz BBPc Q6E Q6Y QI3 QrD QIo QMu QZN QwJ Qer QyZ QIQ Qqx Qnh QGe QsF QSa QMV QWz Q7h.
Import Qai1.
Import QGs QzD.
Import Q1A QKo QRg QAJ QY QT QU Qq3 QaiY Qaq Qadl Qbg QaK Ql5 QQ Qab QI7 QalM QJ QsQ Qag QUw QN QbD QhV Qau.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QKo Qal4 Qfc Qdl QjJ.
Import QV1 QAJ QY QT QU Q1K QHI QBH QN5 Qaq QaI QaC Qaj QaK Ql5 QQ Qbz QN QbD QhV QA2 Qc7 Qau.
Import SourceSemantics Parameters.
Import QY QmE QT QU QJj QNj QxC QjD QaB Qaf QJ Qac QN.
Import words alignment.
Import QG QT QN QJ QQ QbB Qbi Qaf QU Qai QbJ QjM QiO QS5 QY QaG Qf3 Qio QeP QHe Qga Qdj QTB QbZ.
Import Qh2 Qfd Qcs QcH Qie Qae QTS Qaa QcA.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qak Qav Qaq.
Import QU6 QmM QAr Qpb Qh5 QeO.
Import Qab Qdd Qqm.
Import QfA Qk0 QIE QFG Qtt Qbz Qca Qk9 QbK Qan QaK QUW Qcn Qag QXk QhQ Qlt Qbf Qex Qet Qd2 Qac QbS Qns Qfa.
Import QNf QX6.
Import QOg QaJ Qbw QaD Qad Qay QKs Qpo QZ.
Import alignment.
Import QOO.
Import QO3 QAf Qfa QAr QTz Qeu.
Import lemmas.
Import asm.
Import Q3T QiO Qbp Qao Qbc Qax Qan Qc7.
Import QaU Qat QGO QlX Qhp.
Import QfB.
Import QaL QOZ Qac.
Import QR1 Qpl QuU Qbx QaZ Qae Qad QlJ Qa9 QcS.
Import Q5d QaD Qcg QhH Qbl Qaj Qag.

Import Qeb QOF QaJ Qb9 Qm2 Qi8 QaA QhI.
Import Qco Qg0 Qaw QcU QaX QaS QbI Qam.
Import QuC Q3U.
Import Qau Qb2 Qgh Qagd Qd4 Qbh QbE Qaq QaK QqB QAs QfD Qbz Qc7 QAJ QxC.
Import QaI Ql5 Q1K QJj QN5 Qah Qcm QdL QeX Qdj QbM QMg QaC.

Import QalP QaiT Qamm QI7 QafM Qak3 QmY QkR QbC Q2d.
Import QZr QDT QVY Qap Qbk Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.


Import QbS Qaj Qae.
Import Q2h QMg Qbg QbC QI7.
Import QDT Qad QYb QZj Q86 Q5M Q9J.
Import QTq Q9K Qd7 QaY.
Import Q7w Qad7 Qaa3 Qaa4 QpW.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation root:=QG.entry_call.

 



 
End QamA.

Module Q0c.
Import QaG QaZ QcO Qah Qacx QakK QOy QkS Qn6 QnU QSv.
Import QOw Qabt QMr.
Import QJl QzB QLU QKL Qa7 QxW QdS QAl Qdy Ql8 QjD QmE Qan QbM Ql5 Qci.
Import QNo Qvx Q23 QAs QNO Qau Qia.
Import Qqo QrG.

Import Qg1 Qa1 QSk Qeg QdP Qtr Qaf4 QiA.
Import QagY Qp5 Q5C Qct.
Import Qakd Q5D Qakc Qc5 QQP Qp9 QQk QLN.
Import QwC Qgh.
Import Qai1 Qake Q1L Q7x Qt9 Qwu Qrh QsO Qagg Q1V.
Import Qalq QacV QNj.
Import QAJ QnI QA2 Qa8.
Import Q1p Q2E.
Import Q25 Qxq Qahe Qaiv Qs6 Que Q5l Qnz Qih QKc QUe QKS Qt6 Qpg QpQ QNG Q4v QY9 Qhf Qux QaiZ QbD QFe Qbs.
Import Qm9 QIs QlA Qr8 QmQ Qgu QAz QAv Qfm Qbf QbF QcY Qaj Qvf Qb1 QbA QiR QaN Qer QwJ Qra QNQ Qv7 QaF QvH QyZ Qqx Qs7.
Import QNy.
Import Qnh QmD Qdm.
Import QpE QaA QOk QdR QaK Qbz QbE Qbx Quz QzQ Qar Qc7 QhI Qad Qb2.
Import QkH Q4O QJb QOh Qel Qm6 Qpy Qcj Qak Qmg Qi5 QbC QqL Qea QhL Qg2 QpO Qae.
Import Q0k Q6C Qsl Qy0 Qaz Qa6.
Import QsE QWq QN3 QXy QRN QhS QiD Qap Qkp QaT Qqn QcP QcQ QbO Qai Qaa QG QhV Qug.
Import QWp Qtm.
Import Q1J BBCopy Qcq QgD QaR.
Import QdZ Qbl QiK Qpu Qas QT QU Qaq Qa4 Qom QuN QV7 QgM Qzn QGn QQ QYO QSj QjA Qab QhH QtG QJ Qac Qag QjC QN Qao.
Import QMj QY QZ.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.

Import QdZ Qnc Qel Qpy QdR Qcj Qmg Qi5 Qa4 QbC Q6m QuN Qs5 QwW Qea QhL Qg2 QaH QzQ QpO Qar Qb2.
Import QVA QkH Qh3.
Import Qpu Qom QgM QcP QxZ Q0F QEg.
Import QOh QWq QMj Q1M.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QSZ.

Import QTD.


Import Qas.


Import QbO.

Import QbF.
Import Qx6 Qcq Qdv Qeq.
Import QFo QEO Qmi QtC Qef Qdm Qqd QfD QaT.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QIH QjA QPZ QzI Qb1 QdF Qfm QaF QaN QbA QcY QrS Qkp Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM QEu Qgu BBCopy.
Import Qy1 QBn QqJ Qs3.
Import Qs7.
Import QmQ QC8.
Import Qsz BBPc Q6E Q6Y QI3 QrD QIo QMu QZN QwJ Qer QyZ QIQ Qqx Qnh QGe QsF QSa QMV QWz Q7h.
Import Qai1.
Import QGs QzD.
Import Q1A QRg Qq3 QaiY Qadl Qbg QI7 QalM QsQ QUw.
Import QKo Qal4 Qfc Qdl QjJ.
Import QV1 QAJ Q1K QHI QBH QN5 QaI QaC Ql5 QbD QhV QA2 Qau.
Import QmE QJj QNj QxC QjD QaB.
Import QG QT QN QJ QQ QbB Qbi Qaf QU Qai QbJ QjM QS5 QY QaG Qf3 Qio QeP QHe Qga Qdj QTB QbZ.
Import Qh2 Qfd Qcs QcH Qie QTS Qaa QcA.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qak Qav Qaq.
Import QU6 QmM Qpb Qh5 QeO.
Import Qab Qdd Qqm.
Import QfA Qk0 QIE QFG Qtt Qbz Qca Qk9 QbK QaK QUW Qcn QXk QhQ Qlt Qbf Qex Qet Qd2 QbS Qns.
Import QNf QX6.
Import QOg QaJ Qbw Qay QKs Qpo QZ.
Import QOO.
Import QO3 QAf Qfa QAr QTz Qeu.
Import Q3T QiO Qbp Qao Qbc Qax Qan Qc7.
Import QaU Qat QGO QlX Qhp.
Import QfB.
Import QaL QOZ Qac.
Import QR1 Qpl QuU Qbx QaZ Qae Qad QlJ Qa9 QcS.
Import Q5d QaD Qcg QhH Qbl Qaj Qag.

Import Qeb QOF QaJ Qb9 Qm2 Qi8 QaA QhI.
Import Qco Qg0 Qaw QcU QaX QaS QbI Qam.
Import QuC Q3U.
Import Qau Qb2 Qgh Qagd Qd4 Qbh QbE QqB QAs QfD Qbz Qc7 QAJ QxC.
Import QaI Ql5 Q1K QJj QN5 QdL QeX Qdj QbM QMg QaC.

Import QalP QaiT Qamm QI7 QafM Qak3 QmY QkR QbC Q2d.
Import QZr QDT QVY Qap Qbk Qad.
Import Q7w Qad7 Qaa3 Qaa4 QpW.

Import QajO QY QmE Qah QU QNj Qcm Ql8 Qrh Qaq QaK QEY QQ QnI Qac QN Qcu.
Import QjA.
Import SourceAllocation.
Import QakD QajO Q6D Q1L Q7x QNX Q25 Qby Qas QY QcX Qih Qcq Qmg QQ QE1 QafO QIO Qagg QNG Qac Qal8 Qal9 Qlp Qhf QeH QbD QhV QgD.
Import QalO Q7O.
Import Qnz Qrh.
Import QnI QsO Qaq Ql8 QU QbE QLM Qp9 Qct QaG Qr5 QNj QacV Qalr QajP.
Import Qama Qakb QjD Qaf9 QcP Qab.
Import Q9t Q0r QZ8 Qc1 QGm QmL Qc5 QZ Qaw Qc6 Qak7 QaaT Qi0.
Import Q0t QaeM Qaal Q3p QafP QV1.
Import Qaz Qdp QjA QLx QxZ QaJ.
Import Qb5 Qan QN QT QJ Qaf Qax Q1E Qid Qa7 QaK.
Import QMe Q1G QZ7 Qaa.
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
Import QbP QaK QJ Qaf QN QT QIV Qqk Qaq QZ Qb5 QQ ProtectedGlobal Qah QeT QeM QdM Qbl Qag QgO QdL QeX Qhk QqF QkI QLG QcO Qcm Qa7 Qan Qaa Qbt QbK QkS Qa4 QY QrP.
Import panSem.
Import Qhk Qlh Qcj.
Import Qel QJh Q0D QeR QG.
Import QlY QuT Qbg.
Import Qr7 QMo QKJ QB3 QGY QJP QQf Qbt QbC Qa4 QaK QbM QU QN QT Qaf Qab QQ Qlp QeH QaE QiL QY QaT ProtectedGlobal QIV Qqk Qan Qaw Qas Qb5 Qgc QkI QkS QbS Qbl Qad Qae QaD Qac Qaq.
Import QKj Q4d Q3n QHw QaG Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0 Qaj.
Import Qci QaL Qag Q4x QeT Qax Qah QcO Qc8 QjH QdM QSB QJ.
Import Qa7 QYz Qaa Q1F Ql8 QjD QaM QYy Qut.
Import lemmas.
Import QT QN QU QbO Qdd QhJ Qaq QaK QhQ Qec QaR Qbf QJ Qac.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import alist.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx QeM.
Import extra.
Import Q3z Q0E.
Import Q2c QkI QiZ QGY QlY.
Import QLG Qnw QlQ Qfc.

Import Q4Q QKL QH0 QJP QrP QH6.


Import QJl QNo Qa7 QxW QdS QAl Qdy Ql8 QjD QnI QsO Qnz Qt9 Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU Qab Qaa Qci QbE QgD Qac Qag QcO Qah Qau QkS QnU.
Import Qmc Qce QbW.
Import QLU QUY QzB Qn6.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qhl QcS QlH Qjj.

Import QbT QlM Qap.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qa6 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc QiL.
Import Qr7 QMo QZY QKR QKJ Qbt.
Import QdM QeR Qel QJh.
Import Qod Qbk.
Import Qgc QBf Qwz QiG.
Import QXP.
Import QiA Qg1 QdZ QB3.
Import Qeg.
Import Qb5 QbO Qdd QhJ QhQ.


Import QaC Qfo Qi9 QaW QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L QgE QE2 Q6Q Qt9 QpE.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QjC QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qay Qat Qbq Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qdy QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Qrh QmE Qa7 Q7N QbE QdR Qc7 QsO ProtectedGlobal.
Import QaG.
Import QR8 QDP Qcq.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.
Import QD3 Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ.
Import QtP.
Import Qax QKG QeV.
Import QLh Qgh Qvk.

Import QAs QdL QeX Qdj.
Import QxC Qbs.
Import QeP Qdg Qoh Qav.



Import Q2h QMg Qbg QbC QI7.
Import QDT Qad QYb QZj Q86 Q5M Q9J.
Import QTq Q9K Qd7 QaY.
Import Q8t Q8K QUY QK7.
Import QXd QxG Qab Qae QaT QZ QcZ QbH Qb1 QdF QbA Qak QGb QG6 Qah Qcm QqB Qaa QaR.
Import QcQ Qdl QLf QxL QbD Q67 QjJ QaK Qbz.
Import Qai.
Import Qtc.
Import QU.
Import QpT.
Import QaM.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag.
Import QQ QzA QG5 QbM.

Import Ql8 Qc6 Qbo QbK Qno.
Import QxJ.
Import Qkd QLg QjD Qw0.
Import Qaaw Qa4 QrR QbS.
Import Qbf QbF Qau QY QeN Qac Qaj QcX QaB QbQ Qee QgU QmZ QiR Qfm Qi2 Qec QJ QN QG Qmq Qux QcY QaF QaN QT Qaf.
Import Qmz.
Import QGy QaZ Qa0 Qqb QG8 Qur Qpj QjH QDw.
Import ffi.
Import QT QN Qaa QRr Qjj.
Import Qnb.
Import Qqr QjC QxC.
Import Qaf Qaac QsO.
Import QaaQ QJj QSk QQ Qaq Qdl Qbs QbD QaM Qaj QaC Qnj QY Qt9 QjD.
Import Qc8 QuM QcX QVz Qrm Qod Qa1.
Import Q4i QwM Qd7 Q3N QZ QbE QuZ QV0 Qeq QdF Qi2 QK7.
Import QC0 QVm.
Import QJ QaeI Qid QMg.
Import Q1p Q2E QalQ QamA.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.

 



Lemma repayment_union_mono {F}(s:state 64 F)(P Q:word 64->Prop):
(forall a,Q a ->P a) ->repayment_union_sites s P ->repayment_union_sites s Q.
Proof.
intros Sub Sites en dst src R D Src;destruct(Sites en dst src R D Src)as[Z|[Upd|[(c & Fc & Sm & Low)|(ok & on & oo & oc & sz & st & Rd & Hi)]]].
- left;exact Z.
- right;left;intros u key val Ru T K V;destruct(Upd u key val Ru T K V)as[(ks & stride & nodes & rt & live & tag & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8)|Free].
+ left;exists ks,stride,nodes,rt,live,tag.
refine(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7 _))))))).
intros leaf Lf Pth;destruct(A8 leaf Lf Pth)as(NZ & Same & Acc).
exact(conj NZ(conj Same(fun a A=>Acc a(Sub a A)))).
+ right;intros z rv Run;destruct(Free z rv Run)as(W & Dis & Wr);exists W;split;[intros a A B;exact(Dis a(Sub a A)B)|exact Wr].
- right;right;left;exists c;split;[exact Fc|split;[exact Sm|intros a A;exact(Low a(Sub a A))]].
- right;right;right;exists ok,on,oo,oc,sz,st;split;[exact Rd|intros a A;exact(Hi a(Sub a A))].
Qed.





 
Definition return_call (p:prog 64):bool:=match p with
| Call _ f _=>member_name [strlit "incorporate_child_on_success";strlit "create_finish"] f
| DecCall _ _ f _ _=>member_name [strlit "incorporate_child_on_success";strlit "create_finish"] f
| _=>false end.
Definition return_mark (p:prog 64):bool:=existsb return_call(subs p).
Definition finish_members:=Eval vm_compute in grow_preparation 24(source_callees (function_body guestFn_finish_child)).
Example finish_lexical_scope:
forallb(excluded_entry return_mark (member_name finish_members))(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)(member_name finish_members))(functions guestAst)=true /\
excludes_site(fun _=>false)(member_name finish_members)(function_body guestFn_finish_child)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma finish_lexical {F}(en u:state 64 F)q:code en=guest_table ->reached QcX.finish_body en q u ->
return_mark q=true ->lreach(function_body guestFn_finish_child)en q u.
Proof. destruct finish_lexical_scope as(M & C & B);exact(reached_mark_is_lexical _ _ _ _ _ _ M C B). Qed.
Example return_marks:return_mark incorporate_success_call=true /\return_mark finish_dispatch=true /\
return_mark creation_finish_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma merge_entry {F}(s t:state 64 F):evaluate(incorporate_success_call,s)=(None,t) ->
exists args body ls rt,QJ.entry_call s(strlit "incorporate_child_on_success")args body ls rt.
Proof.
intro Run;unfold incorporate_success_call in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Clock in Run;[discriminate Run|].
exists [Var Local(strlit "child")],p,ls,sh,vs;split;[exact A|split;[exact L|now apply N.eqb_neq]].
Qed.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context (KeepGood:forall s t, (forall i,List.In i [32;64;192] ->gas_cell t parent i=gas_cell s parent i) -> Good s -> Good t).
Local Lemma good_frame(s t:S):state_frame t=state_frame s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory t=memory s). Qed.

Lemma created_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
(forall u,eval (set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
evaluate(successful_create_result,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->Good u) ->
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
pose proof(read_cell_word _ _ _ _ (QU.increment_eval x _ _ (n2w 160) Cx) E) as Cell.
change(gas_cell s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as <-.
assert(T:eval x test=Some(ValWord(n2w 0))) by(unfold test;cbn [eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(successful_create_result,x)=(r,v)) in Choice.
assert(Ex:has_word x(strlit "empty")empty)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with (s:=v);[reflexivity|exact(Arm v T Choice)].
Qed.

Theorem meter_created (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall u o,eval (set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
evaluate(successful_create_result,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(created_choice s u child empty o K Ch Empty Flag
(fun z T R=>Arms z o T R F) B F). }
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(meter_release parent prev Gap Good KeepGood u t _ Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.

Lemma created_merge_site {F} p0(start u:state 64 F) empty:
reached p0 start finish_dispatch u ->has_word u(strlit "kind")(n2w 2) ->
FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty) ->
eval(set_var(strlit "empty")(ValWord empty)u)(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
reached p0 start incorporate_success_call(set_var(strlit "empty")(ValWord empty)u).
Proof.
intros At K E T.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval u create_dispatch_guard=Some(ValWord(n2w 1)))by(unfold create_dispatch_guard;cbn [eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ A0(branch_run create_dispatch_guard _ _ u _ G))as A1.
change(reached p0 start create_dispatch u)in A1;rewrite(proj1 create_choice_shape)in A1.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run _ _ (Var Global(strlit "evm_empty")) _ u (ValWord empty) E eq_refl))as A2.
rewrite(proj2 create_choice_shape)in A2.
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ T))as A3.
change(reached p0 start successful_create_result(set_var(strlit "empty")(ValWord empty)u))in A3.
rewrite create_success_structure in A3;exact(reached_child _ _ _ _ _ _ A3(seq_left_run _ _ _)).
Qed.

 
Lemma created_arm_pay (s t:St) child parent prev hp P r:
mapped s ->has_word s(strlit "child")child ->frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
startup_stack s parent prev ->return_bank s parent prev ->heap_ptr_at s hp ->w2n hp<=scratchStart ->
owned_merge_log s parent P ->repayment_union_sites s(paid_slots parent) ->
(forall a,evaluate(incorporate_success_call,s)=(None,a) ->parent_fields s a parent) ->
evaluate(successful_create_result,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Ch Fr Gap Low Room Stack Bank Hp Hi Log Union Fields Run Flow;rewrite create_success_structure in Run.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(c & Merge & Tail).
pose proof(Fields c Merge)as Keep;pose proof(mapped_preserved _ _ _ _ Merge M)as Mc.
pose proof(pre_keys incorporate_success_call s c None(proj1 M)ltac:(cbn;tauto)Merge)as K.
pose proof(returned_merge_debit s c parent child hp P M Fr Gap (proj1 Stack) Ch Hp Hi Log Union Merge)as Pay.
destruct Stack as(Act & Cur & (ew & Emp) & (base & sp & cap & fp & top & Rest)).
assert(Stc:startup_stack c parent prev).
{ split;[exact(kept_active s c parent K Act)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(kept_empty s c ew K Emp)|]]].
exists base,sp,cap,fp,top;rewrite !Keep by(unfold success_parent_fields;cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest. }
assert(Bc:return_bank c parent prev).
{ refine(return_bank_frame s c parent prev _ Bank);intros i I;apply Keep;unfold success_parent_fields;cbn in I|-*;tauto. }
pose proof(creation_result_slots c t parent prev r Mc Fr Stc Low Room Bc Tail Flow)as Slots.
rewrite(spendable_cells c t parent)by(intros i I;apply Slots;cbn in I|-*;tauto);exact Pay.
Qed.

Lemma scratch_order_up a b gs:a<=b ->scratch_order a gs ->scratch_order b gs.
Proof. intros Le(fp & sp & F & T & A & B);exists fp,sp;split;[exact F|split;[exact T|lia]]. Qed.
End Q0c.

Module QM3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi Qao8 QsF BBCopy QiY Qgu QCJ Qc5 QT Qdm QaT Qfm Qbf QbF Qaq QcY Qaj Qbu Qjf Qcq Qak QaO QJu Qeq Qb1 QbA QQ QaR QiR Qab Qbfg QbYI QxZ Qai QaN QJ Qg2 Qac Qaa QaH QN QtQ Qv7 QG QaF QIQ Qqx QQ2 QTd Qgo Qxt QaS Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Import ListNotations.

Definition selected_sender_rows(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QM3.

Module QW5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qj2 QxH QJ4 QTc Qai Qjg Qjy QhA Qaa QN QSy QAW QM3 QtQ QG Qqx Qm7.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst guest_table evaluate.
End QW5.

Module QabC.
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
Import Qc4 QQV Qb0 QfZ Qb3 QY QT Qah QU QbH QcR Qav Qa0e Qak QaO QdN QaMB Qb3i QQ Qab Qai QJ Qac Qoo Qaa QN QG Qaca Qao Qkm Qae.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Definition output_slot_history {F}(start:state 64 F) lower bo off i:=
previous_slot_writes start lower bo off i /\
forall b z h t,reached QG.entry_call start first_system_site b ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
evaluate(beacon_call,b)=(None,z) ->reached first_system_site b history_call_site h ->
state_frame h=state_frame z ->clock h<=clock z ->evaluate(history_call,h)=(None,t) ->
lower<=clock t ->gas_cell t bo off=gas_cell b bo off.
End QabC.

Module QcFE.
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
Import Qm9 Qj2 BBCall QaEY QnG BBCopy QQI QkP Qb0 Qgu QzC Qn5 QaAM QAv QaT Qfm Qbf QbF QcY Qaj QgO Qavi Qb1 Qdg QbA QaR QiR Qoq Qai QaN Qoc Qjg Qjy QhA QAA Qly QeB QAW QCi Qv7 QG QaF Qzo Qpc QYJ QyZ Qqx QbtH Qm7 QM0 QTd Qay.
Import Qab QQ Qak QN QJ Qbjl QaSQ QaAL QHs Qac Qdm Qaq.
Import Qs7 Qvf.
Import QbJf QaRS.
Import Qb6d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qce4 Qcq QO8 Qdl QcQ Qom Qav QHs.
Import Qm9 Qmi Qao8 Qj2 QnG QkP Qb0 QzC Qn5 QAv QaK QaO Qeq QavC QTc QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QSy QAW Qawl QCi QG QvH Qzo Qpc QYJ QyZ Qqx Qbjl Qs7 Qce3 Qm7 QM0 QTd QarU.
Import QUE QbS5 QZk QIQ.
End QcFE.

Module Qc0J.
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
Import Qm9 Qj2 BBCall QaEY QnG BBCopy QQI QkP Qb0 Qgu QzC Qn5 QaAM QAv QaT Qfm Qbf QbF QcY Qaj QgO Qavi Qb1 Qdg QbA QaR QiR Qoq Qai QaN Qoc Qjg Qjy QhA QAA Qly QeB QAW QCi Qv7 QG QaF Qzo Qpc QYJ QyZ Qqx QbtH Qm7 QM0 QTd Qay.
Import Qab QQ Qak QN QJ Qbjl QaSQ QaAL QHs Qac Qdm Qaq.
Import Qs7 Qvf.
Import QbJf QaRS.
Import Qb6d.
Import QbJg QcFE.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qce4 Qcq QO8 Qdl QcQ Qom Qav QHs.
Import Qm9 Qmi Qao8 Qj2 QnG QkP Qb0 QzC Qn5 QAv QaK QaO Qeq QavC QTc QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QSy QAW Qawl QCi QG QvH Qzo Qpc QYJ QyZ Qqx Qbjl Qs7 Qce3 Qm7 QM0 QTd QarU.
Import QUE QbS5 QZk QIQ.
End Qc0J.

Module Qdzv.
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
Import Qm9 Qj2 BBCall QaEY QnG BBCopy QQI QkP Qb0 Qgu QzC Qn5 QaAM QAv QaT Qfm Qbf QbF QcY Qaj QgO Qavi Qb1 Qdg QbA QaR QiR Qoq Qai QaN Qoc Qjg Qjy QhA QAA Qly QeB QAW QCi Qv7 QG QaF Qzo Qpc QYJ QyZ Qqx QbtH Qm7 QM0 QTd Qay.
Import Qab QQ Qak QN QJ Qbjl QaSQ QaAL QHs Qac Qdm Qaq.
Import Qs7 Qvf.
Import QbJf QaRS.
Import Qb6d.
Import QbJg QcFE.
Import QtQ Qc0J.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qce4 Qcq QO8 Qdl QcQ Qom Qav QHs.
Import Qm9 Qmi Qao8 Qj2 QnG QkP Qb0 QzC Qn5 QAv QaK QaO Qeq QavC QTc QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QSy QAW Qawl QCi QG QvH Qzo Qpc QYJ QyZ Qqx Qbjl Qs7 Qce3 Qm7 QM0 QTd QarU.
Import QUE QbS5 QZk QIQ.
End Qdzv.

Module Qdzw.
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
Import Qm9 Qj2 BBCall QaEY QnG BBCopy QQI QkP Qb0 Qgu QzC Qn5 QaAM QAv QaT Qfm Qbf QbF QcY Qaj QgO Qavi Qb1 Qdg QbA QaR QiR Qoq Qai QaN Qoc Qjg Qjy QhA QAA Qly QeB QAW QCi Qv7 QG QaF Qzo Qpc QYJ QyZ Qqx QbtH Qm7 QM0 QTd Qay.
Import Qab QQ Qak QN QJ Qbjl QaSQ QaAL QHs Qac Qdm Qaq.
Import Qs7 Qvf.
Import QbJf QaRS.
Import Qb6d.
Import QbJg QcFE.
Import QtQ Qc0J.
Import Qyz Qayl Qdzv.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qce4 Qcq QO8 Qdl QcQ Qom Qav QHs.
Import Qm9 Qmi Qao8 Qj2 QnG QkP Qb0 QzC Qn5 QAv QaK QaO Qeq QavC QTc QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QSy QAW Qawl QCi QG QvH Qzo Qpc QYJ QyZ Qqx Qbjl Qs7 Qce3 Qm7 QM0 QTd QarU.
Import QUE QbS5 QZk QIQ.
End Qdzw.

Module Qdzx.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qb6c Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 Qdzw Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qdzx.

Module Qdzy.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 Qdzx Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qdzy.

Module Qdzz.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 Qdzy QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qdzz.

Module QdzA.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 Qdzz QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzA.

Module QdzB.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzA QaLr QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzB.

Module QdzC.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzB QaOr QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzC.

Module QdzD.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzC QaPj QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzD.

Module QdzE.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzD QaLs QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzE.

Module QdzF.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzE QaL9 QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzF.

Module QdzG.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzF QaOs QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzG.

Module QdzH.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzG QaQ0 QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzH.

Module QdzI.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzH QaSP QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzI.

Module QdzJ.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzI QaT3 QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzJ.

Module QdzK.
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
Import Qm9 Qyz Qj2 QnG QkP Qb0 QzC Qa7h Qn5 QAv QgO Qvf Qavi Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QtQ QCi QG QvH Qzo Qpc QyZ Qqx Qs7 QdzJ QaUV QSy QTc QxH Qaa QAz Qm7 QM0.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End QdzK.
