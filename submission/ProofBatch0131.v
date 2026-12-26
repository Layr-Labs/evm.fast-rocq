From Candidate Require Import ProofBatch0130 ProofBatch0099 ProofBatch0035 ProofBatch0125 ProofBatch0129 ProofBatch0124 ProofBatch0061 ProofBatch0062 ProofBatch0092 ProofBatch0085 ProofBatch0004 ProofBatch0077 ProofBatch0079 ProofBatch0076 ProofBatch0089 ProofBatch0053 ProofBatch0057 ProofBatch0119 ProofBatch0066 ProofBatch0081 ProofBatch0013 ProofBatch0023 ProofBatch0001 ProofBatch0120 ProofBatch0000 ProofBatch0039 ProofBatch0003 ProofBatch0127 ProofBatch0082 ProofBatch0011 ProofBatch0033 ProofBatch0093 ProofBatch0056 ProofBatch0075 ProofBatch0064 ProofBatch0034 ProofBatch0096 ProofBatch0103 ProofBatch0080 ProofBatch0094 ProofBatch0088 ProofBatch0100 ProofBatch0084 ProofBatch0060 ProofBatch0006 ProofBatch0007 ProofBatch0054 ProofBatch0045 ProofBatch0024 ProofBatch0002 ProofBatch0126 ProofBatch0123 ProofBatch0059 ProofBatch0046 ProofBatch0040 ProofBatch0086 ProofBatch0021 ProofBatch0071 ProofBatch0121 ProofBatch0122 ProofBatch0083 ProofBatch0058 ProofBatch0055 ProofBatch0095 ProofBatch0110 ProofBatch0063 ProofBatch0051 ProofBatch0028 ProofBatch0091 ProofBatch0067 ProofBatch0018 ProofBatch0014 ProofBatch0090 ProofBatch0022 ProofBatch0012 ProofBatch0113 ProofBatch0068 ProofBatch0069 ProofBatch0073 ProofBatch0072 ProofBatch0118 ProofBatch0087 ProofBatch0128 ProofBatch0032 ProofBatch0043 ProofBatch0115 ProofBatch0078 ProofBatch0098 ProofBatch0104 ProofBatch0102 ProofBatch0029 ProofBatch0070 ProofBatch0074 ProofBatch0009 ProofBatch0019 ProofBatch0038 ProofBatch0107 ProofBatch0036 ProofBatch0101 ProofBatch0026 ProofBatch0108 ProofBatch0044 ProofBatch0097 ProofBatch0010 ProofBatch0025 ProofBatch0020 ProofBatch0105 ProofBatch0116 ProofBatch0117 ProofBatch0008 ProofBatch0037 ProofBatch0109.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list extra.

Module Qz3400.
Import Qz33c7 Qz33c8.
Import Qz473.
Import Qz33c9 Qz313e Qz333d Qz1197 Qz2081 Qz1d59 Qz90 Qz1911.
Import Qz33d9 Qz1a59 Qz18bb Qz3313.
Import Qz1d6c Qz242d Qz1f4f Qzd62 Qzf0a Qz2e5e Qz13d6 Qz1b19 Qz1bf Qz2e3 Qz113c Qz22 Qzd57 Qz2ecf Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz2e71 Qz3260 Qz33da Qz33db Qz33ca Qz2ea6 Qz2ea3 Qz30ef Qz30f1 Qz3115 Qz313b Qz1b90 Qzf0b Qz5 Qz67b Qz1181 Qz1d Qz162.
Import Qz33de.
Import Qz437.
Import Qz33dc Qz210f.
Import Qz1f23 Qz2e6f Qz216a Qzef9.
Import Qz33ed Qz30d3 Qz1830.
Import Qz12f9.
Import Qz45b Qz2292 Qz1f25.
Import Qz33f0 Qz33f1 Qz33f9 Qz333a Qz30fd Qz2e8f Qz18a4 Qzd6b Qz18f8 Qzd68 Qz2640 Qzd6c.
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
Import Qzd6b Qz1ace Qz21c2 Qz1ef2 Qz21e4 Qz21b1 Qz20fd Qz248f Qz242d Qz1a59 Qz2640 Qz2161 Qz1d6e Qz1cc2 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2e5e Qz2e62 Qz13d6 Qz1b19 Qz436 Qz1f52 Qz1bf Qze5 Qzd8a Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz1bed Qz1f28 Qzf1e Qz17 Qz946 Qz2ff Qz2ea9 Qz60f Qz31f Qz7e Qz115a Qz50 Qz51 Qz2eb5 Qz2e71 Qz31ae Qz3060 Qz2eb0 Qz2eb2 Qz2ea0 Qz30ef Qz30f1 Qz3115 Qz31a8 Qz313b Qz31b6 Qz31b7 Qz31bd Qz31ab Qz31bf Qz2ec3 Qz1b90 Qz1a3 Qzd6c Qzf0b Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz6b0 Qz189c.
Import Qz313d Qz31c0.
Import Qz33fa Qz33f8 Qz33e1 Qz33fc Qz33fd Qz33fe Qz3260 Qz67b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Theorem registered_paid_dispatch op input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
placed_frame_buffer s ev ->readable_target bs tx msg fence first s ev ->(op=241 \/op=242) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
creation_journal_names s log ->handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=function_body(opcode_decl op) in forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\driver_stack_placed z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal (Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia) Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(warm_links_from_rows s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(cut_dispatch_arenas start s lower M (Qz437.declaration_base _ _ _ D) U Pair Site ltac:(lia))as Arena.
destruct(registered_paid_handler tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin
(conj Gh(covered_same _ _ _ _ s h E Rs)) Tables (conj Floor(conj Order Handles)) Child W1 W2 Target (proj1 Journal)
(fun b len H=>or_introl H)
(fun en mid=>registered_paid_child tag input ctxt s0 k lower s en mid ev rec bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub U Pair (proj1 Work) Fr Gap Incl Room))as((Post & _) & Placed).
exact(conj Post Placed).
Qed.
End Qz3400.

Module Qz3401.
Import Qz473.
Import Qz33c9 Qz313e Qz333d Qz1197 Qz2081 Qz1d59 Qz90 Qz1911.
Import Qz33d9 Qz1a59 Qz18bb Qz3313.
Import Qz1d6c Qz242d Qz1f4f Qzd62 Qzf0a Qz2e5e Qz13d6 Qz1b19 Qz1bf Qz2e3 Qz113c Qz22 Qzd57 Qz2ecf Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz2e71 Qz3260 Qz33da Qz33db Qz33ca Qz2ea6 Qz2ea3 Qz30ef Qz30f1 Qz3115 Qz313b Qz1b90 Qzf0b Qz5 Qz67b Qz1181 Qz1d Qz162.
Import Qz33de.
Import Qz437.
Import Qz33dc Qz210f.
Import Qz1f23 Qz2e6f Qz216a Qzef9.
Import Qz33ed Qz30d3 Qz1830.
Import Qz12f9.
Import Qz45b Qz2292 Qz1f25.
Import Qz33f0 Qz33f1 Qz33f9 Qz333a Qz30fd Qz2e8f Qz18a4 Qzd6b Qz18f8 Qzd68 Qz2640 Qzd6c.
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
Import Qzd6b Qz1ace Qz21c2 Qz1ef2 Qz21e4 Qz21b1 Qz20fd Qz248f Qz242d Qz1a59 Qz2640 Qz2161 Qz1d6e Qz1cc2 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2e5e Qz2e62 Qz13d6 Qz1b19 Qz436 Qz1f52 Qz1bf Qze5 Qzd8a Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz1bed Qz1f28 Qzf1e Qz17 Qz946 Qz2ff Qz2ea9 Qz60f Qz31f Qz7e Qz115a Qz50 Qz51 Qz2eb5 Qz2e71 Qz31ae Qz3060 Qz2eb0 Qz2eb2 Qz2ea0 Qz30ef Qz30f1 Qz3115 Qz31a8 Qz313b Qz31b6 Qz31b7 Qz31bd Qz31ab Qz31bf Qz2ec3 Qz1b90 Qz1a3 Qzd6c Qzf0b Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz6b0 Qz189c.
Import Qz313d Qz31c0.
Import Qz33fa Qz33f8 Qz33e1 Qz33fc Qz33fd Qz33fe Qz3260 Qz67b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Theorem registered_quiet_dispatch op input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
placed_frame_buffer s ev ->(op=244 \/op=250) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
creation_journal_names s log ->handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=function_body(opcode_decl op) in forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\driver_stack_placed z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal (Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia) Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(warm_links_from_rows s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(cut_dispatch_arenas start s lower M (Qz437.declaration_base _ _ _ D) U Pair Site ltac:(lia))as Arena.
destruct(registered_quiet_handler tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin
(conj Gh(covered_same _ _ _ _ s h E Rs)) Tables (conj Floor(conj Order Handles)) Child W1 W2)as((Post & _) & Placed).
exact(conj Post Placed).
Qed.
End Qz3401.

Module Qz3402.
Import Qz33d9 Qz1a59 Qz18bb Qz3313.
Import Qz1d6c Qz242d Qz1f4f Qzd62 Qzf0a Qz2e5e Qz13d6 Qz1b19 Qz1bf Qz2e3 Qz113c Qz22 Qzd57 Qz2ecf Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz2e71 Qz3260 Qz33da Qz33db Qz33ca Qz2ea6 Qz2ea3 Qz30ef Qz30f1 Qz3115 Qz313b Qz1b90 Qzf0b Qz5 Qz67b Qz1181 Qz1d Qz162.
Import Qz33de.
Import Qz437.
Import Qz33dc Qz210f.
Import Qz1f23 Qz2e6f Qz216a Qzef9.
Import Qz33ed Qz30d3 Qz1830.
Import Qz12f9.
Import Qz45b Qz2292 Qz1f25.
Import Qz33f0 Qz33f1 Qz33f9 Qz333a Qz30fd Qz2e8f Qz18a4 Qzd6b Qz18f8 Qzd68 Qz2640 Qzd6c.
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
Import Qzd6b Qz1ace Qz21c2 Qz1ef2 Qz21e4 Qz21b1 Qz20fd Qz248f Qz242d Qz1a59 Qz2640 Qz2161 Qz1d6e Qz1cc2 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2e5e Qz2e62 Qz13d6 Qz1b19 Qz436 Qz1f52 Qz1bf Qze5 Qzd8a Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz1bed Qz1f28 Qzf1e Qz17 Qz946 Qz2ff Qz2ea9 Qz60f Qz31f Qz7e Qz115a Qz50 Qz51 Qz2eb5 Qz2e71 Qz31ae Qz3060 Qz2eb0 Qz2eb2 Qz2ea0 Qz30ef Qz30f1 Qz3115 Qz31a8 Qz313b Qz31b6 Qz31b7 Qz31bd Qz31ab Qz31bf Qz2ec3 Qz1b90 Qz1a3 Qzd6c Qzf0b Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz6b0 Qz189c.
Import Qz313d Qz31c0.
Import Qz33fa Qz33f8 Qz33e1 Qz33fc Qz33fd Qz33fe Qz3260 Qz67b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem registered_destruct_dispatch input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
creation_journal_names s log ->handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\startup_stack z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal (Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup L) Handles))). }
destruct(Links bs tx Bs Ts)as(Fields & Linked & _).
assert(Init:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj(proj2(proj2(proj1 Handles)))(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia) Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
set(wide:=fun p len=>owns p len \/O p len).
pose proof(join_reservations s bs tx msg fence first owns O (proj1(proj1 Gs))(proj1 Seed))as Wide.
assert(Sh:Inv h).
{ refine(store_operand s h bs pl rows n bo arr tx log buf msg fence first ws kb O Before After _ Seed).
split;[exact(f_equal (@globals 64 _) E)|split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]]].
intros;now rewrite(f_equal (@memory 64 _) E:memory h=memory s). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s h E
(conj(conj Wide(proj2(proj1 Gs))) Links))as WideH.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
destruct(registered_destruction_body input ctxt s0 k kb ws O cell dir floor packet stop wide s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Work Site U Pair Before After Ms Fetch B Target Order Floor Cut Init Journal Startup Under Nib Sp Pl Bounds ltac:(lia) Room
(fun p len H=>or_introl(Sub p len H))(fun p len H=>or_intror H) Log (proj1 Seed)
ltac:(intros p size Rel;right;exists ev,rec;split;[now left|exact Rel])
h z r At E Sh WideH (covered_same _ _ _ _ s h E (covered_incl s dir (w2n arr+128) (w2n tx) sel O (fun p len H=>or_introl H) Rs))
(startup_stack_data s h ev rec (f_equal (@memory_globals _) E)Startup) Body Flow ltac:(lia))as(((T & Cat) & Names) & St).
exact(conj(conj(conj(runtime_table_restriction z bs tx msg fence first wide owns (fun p len H=>or_introl H) T) Cat) Names) St).
Qed.
End Qz3402.

Module Qz3403.
Import Qz33de.
Import Qz437.
Import Qz33dc Qz210f.
Import Qz1f23 Qz2e6f Qz216a Qzef9.
Import Qz33ed Qz30d3 Qz1830.
Import Qz12f9.
Import Qz45b Qz2292 Qz1f25.
Import Qz33f0 Qz33f1 Qz33f9 Qz333a Qz30fd Qz2e8f Qz18a4 Qzd6b Qz18f8 Qzd68 Qz2640 Qzd6c.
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
Import Qzd6b Qz1ace Qz21c2 Qz1ef2 Qz21e4 Qz21b1 Qz20fd Qz248f Qz242d Qz1a59 Qz2640 Qz2161 Qz1d6e Qz1cc2 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2e5e Qz2e62 Qz13d6 Qz1b19 Qz436 Qz1f52 Qz1bf Qze5 Qzd8a Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz1bed Qz1f28 Qzf1e Qz17 Qz946 Qz2ff Qz2ea9 Qz60f Qz31f Qz7e Qz115a Qz50 Qz51 Qz2eb5 Qz2e71 Qz31ae Qz3060 Qz2eb0 Qz2eb2 Qz2ea0 Qz30ef Qz30f1 Qz3115 Qz31a8 Qz313b Qz31b6 Qz31b7 Qz31bd Qz31ab Qz31bf Qz2ec3 Qz1b90 Qz1a3 Qzd6c Qzf0b Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz6b0 Qz189c.
Import Qz313d Qz31c0.
Import Qz33fa Qz33f8 Qz33e1 Qz33fc Qz33fd Qz33fe Qz3260 Qz67b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem registered_store_dispatch input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\startup_stack z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
assert(Early:w2n(block_key_address bs)+64<=w2n arr+128)by lia.
pose proof X as(St & _).

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart) in Lim.

destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(Order & ws & item & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(history_store_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia) Cache)as Init.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).

assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
set(Ix0:=fun u=>store_bundle u bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G u /\R u).
enough(Rules:
(forall site f args x body ls rt v y,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->Ix0 x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Ix0 y /\ (startup_stack x ev rec ->startup_stack y ev rec)) /\Ix0 h).
{ destruct Rules as(Writers & Entry).
destruct(registered_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns sel
Sub Room Bounds Early
Mh Ev Fr K ltac:(lia) Space ltac:(lia) Order Before Buffer After
(fun site x Lex=>All site x (lreach_reached _ _ _ _ Lex))
(fun site f args x body ls rt v y Choice Lex Here Pre En RunY EndY=>
proj1(Writers site f args x body ls rt v y Choice Lex Here Pre En RunY EndY)) Entry Body Flow ltac:(lia))as(Post & Stack).
split;[exact(proj1(proj2 Post))|].
refine(Stack rec (startup_stack_data s h ev rec (f_equal (@memory_globals _) E) (proj1 St)) ltac:(lia) ltac:(lia) _).
intros site f args x body ls rt v y Choice Lex Here Pre Live En RunY EndY.
assert(Case:f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct Choice as[<-|[<-|[<-|[<-|[]]]]];auto. }
exact(proj2(Writers site f args x body ls rt v y Case Lex Here Pre En RunY EndY) Live). }
split.
{ intros site f args x body ls rt v y Choice Lex Here (Pre & Rx & ReadX) En RunY EndY.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Lh.
pose proof(cache_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[|].
2:{ intro Live;destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item
Mh Lh Ev Fr K ltac:(lia) Space Order (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch) x site args Lex Here)
as(_ & _ & c & d & Tables).
exact(sstore_warm_stack x y bs pl rows n bo arr tx log builder msg fence first ev rec c d args body ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex)) Fr Live Tables (All site x (lreach_reached _ _ _ _ Lex)) Order En RunY). }
exact(registered_store_warm h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel owns site args body ls rt v cell dir floor packet stop Mh Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch Before Buffer After Lex Here Pre En RunY
(fun p len O=>Sub p len (or_introl O)) Incl Early Bounds Rx ReadX).
- pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,gas_cell h p i=gas_cell s p i)
by(intros p i;change(gas_cell(state_frame h)p i=gas_cell s p i);now rewrite E).
destruct(store_original_layout h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia) Space Order (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Lex Here En)
as(-> & _ & Cx & Ready & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
split.
2:{ intro Live.
refine(dispatch_original_storage_stack input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec
D M (declaration_base _ _ _ D) Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Bs
ltac:(change(w2n bs<=scratchStart);lia) Fr (startup_stack_frame_eq x c ev rec eq_refl Live) _ Cx Ready Arg RunY EndY).
destruct Cx as(_ & _ & _ & height & os & fs & wm & Rm & _).
exists height,os,fs,wm;exact Rm. }
assert(Take:store_bundle y bs pl rows n bo arr tx log buf msg fence first ws kb sel /\cache_motion c y /\
G y /\R y /\
forall base len watch,sel base len ->w2n(block_key_address bs)+64<=w2n base ->
contained_word base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(registered_store_read (function_body guestFn_get_storage_original) input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel
Sub Incl Room Bounds Buffer ltac:(lia) WS
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)
(covered_same _ _ _ _ x c eq_refl ReadX) D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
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
destruct(registered_store_write_site input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v cell dir floor packet stop owns
D Site At U Pair Work ltac:(lia) Mh Fr Ev K ltac:(lia) Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After Track RunY EndY Pre (fun p len O=>Sub p len (or_introl O)) Bounds Under Nib Sp Pl ltac:(lia)
Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Incl Rx ReadX)as(RegY & KeepStack).
exact(conj RegY (KeepStack rec)). }
destruct(current_from_tracked input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Buffer Initial Tracked Lex Here En)
as(-> & Arg & Rem & Ready).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
split.
2:{ intro Live.
destruct Pre as(_ & it & address & inner & (_ & Cx) & _).
refine(dispatch_current_stack input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws it kb ev rec
D M (declaration_base _ _ _ D) Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Bs
ltac:(change(w2n bs<=scratchStart);lia) Fr (startup_stack_frame_eq x c ev rec eq_refl Live) Arg
(All site x (lreach_reached _ _ _ _ Lex)) Order
(cache_frame_eq x c ws it kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
Ready (proj2(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)) RunY EndY). }
assert(Take:store_bundle y bs pl rows n bo arr tx log buf msg fence first ws kb sel /\cache_motion c y /\
G y /\R y /\
forall base len watch,sel base len ->w2n(block_key_address bs)+64<=w2n base ->
contained_word base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(registered_store_read read_storage_body input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel
Sub Incl Room Bounds Buffer ltac:(lia) WS
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)
(covered_same _ _ _ _ x c eq_refl ReadX) D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
(or_intror(conj eq_refl(conj Buffer(conj Rem (All site x (lreach_reached _ _ _ _ Lex)))))) RunY Cut _).
exact(store_operand x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
}
split;[|exact(conj Gh(covered_same _ _ _ _ s h E Rs))].
refine(store_operand s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal (@globals 64 _) E)|split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]]].
intros;now rewrite(f_equal (@memory 64 _) E:memory h=memory s).
Qed.
End Qz3403.

Module Qz3404.
Import Qz51.
Import Qz6b0 Qz3159 Qz314f Qz3151 Qzd6b Qz3150 Qz13e9.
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
Import panLang.
Import Qzedd Qz2192 Qz1d99 Qz3 Qz2a5 Qz1a85 Qze5 Qz1f29 Qzd57 Qz45b Qz1f25 Qz1f28 Qz2e59 Qzf1e Qz17 Qzdfe Qz944 Qz2ff Qz945 Qz31f Qz7e Qz2e71 Qz3189 Qz318b Qz318c Qz30f3 Qz1950 Qz5 Qz100d Qz13e9 Qz9ec Qz6b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz13e8 Qz2e8f Qz3188 Qz333c Qz333a Qz3265 Qz30fd Qzd62 Qz18a4 Qz189c Qz18f8 Qzd68 Qz162 Qz4b Qz50 Qz67b.

Theorem registered_load_body {F}(h t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=F) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,sel p len ->owns p len) ->w2n(block_key_address bs)+64<=w2n arr+128 ->
G h ->Read h ->
let P:=fun x=>load_prior x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_record_gaps bs tx msg cache ->P h ->
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
P x ->G x ->Read x ->G z) ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->qbb h ev rec t /\G t.
Proof.
intros builder G Read Sub Room Bounds Incl Early Gh Rh P Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 F,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y /\(Read x -> Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max)) Rx)|].
intro C;refine(covered_band dir tx (w2n arr+128) sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q (_ & Eq);apply W;lia. }
set(J:=fun x=>P x /\G x /\Read x \/G t).
(* sload_observe allows an arbitrary code field between observations.
    Close the invariant under equality of the observed data. *)
set(I:=fun x:state 64 F=>forall z:state 64 F,memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->J z).
assert(Close:forall x,mapped x ->J x ->I x).
{ intros x Mx [(Prior & Rx & C)|Result] z E D B;[left|now right].
destruct(Older x z Mx D B ltac:(intros;now rewrite(f_equal snd E:globals z=globals x))
ltac:(intros;now rewrite(f_equal fst E:memory z=memory x)) Rx)as(Rz & Cz).
split;[|exact(conj Rz(Cz C))].
refine(load_prior_heap x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ D B _ Prior).
all:try (intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x). }
assert(End:qbb h ev rec t /\I t).
2:{ destruct End as(Stack & End);destruct(End t eq_refl eq_refl eq_refl)as[(R & Result & _)|Result];exact(conj Stack Result). }
refine(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ (Close h M (or_introl (conj Init(conj Gh Rh)))) Q Run Good).
- intros x z E D B H u Eq Dom Byte;exact(H u (eq_trans Eq E)(eq_trans Dom D)(eq_trans Byte B)).
- intros site f args Stack Here x body ls rt r z At (Bank & Previous) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
apply(Close z (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M At))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior & Rx & C)|Result];[left|now right].
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj (proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(Older x z (path_mapped _ _ _ _ M At) Dom Byte (fun k I=>Keys k(in_or_app _ _ _ (or_intror I))) LowW Rx)as(Rz & Cz).
split;[|exact(conj Rz(Cz C))].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(load_prior_heap x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ Dom Byte LowW Prior).
+ intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z r (proj1 Mx) Body).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z r (proj1 Mx) Body).
- intros x z (site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow) Bank Previous Keys Words.
apply(Close z (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M (lreach_reached _ _ _ _ At)))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior & Rx & Cov)|Result];[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(high_keys_banks h x z ev rec Fr Gap Keys Words (proj1 Bank)(proj2 Bank))as Bz.
refine(load_exit_frame G h t x z ev rec site args body ls rt o v _ _ M Fr (proj1(proj1(proj1 Bz)))
Run Good At Here En Body (Get x z site args body ls rt v At Here En Body Prior Rx Cov)).
- intros u w;apply(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns).
- intros stmt u w res Check Mu Fr0 St Action Flow0 R.
destruct(stack_phrase_catalog_footprint stmt u w ev rec 5 res Check Mu Fr0 St Action Flow0)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Action)as(D & _ & B & _).
exact(proj1(Older u w Mu D B (fun k I=>K k(in_or_app _ _ _ (or_intror I))) W R)). }
left;destruct(load_prior_writer h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data & Step).
split;[exact Data|].
exact(registered_load_writer bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Sub Room Bounds sel Incl
h x z ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Early
ltac:(intros ->;discriminate Test) Bank Rx Cov).
Qed.
End Qz3404.

Module Qz3405.
Import Qz31f.
Import Qz6b0 Qz3159 Qz314f Qz3151 Qzd6b Qz3150 Qz13e9.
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
Import panLang.
Import Qz21e4 Qz2192 Qz248f Qz1f12 Qz1d99 Qz1f1e Qz1d6e Qz109f Qzdb Qz3 Qz1bf Qze5 Qzd57 Qz45b Qz12dd Qz1f25 Qzf1e Qz17 Qzdfe Qz60f Qz7e Qz12f9 Qz2e71 Qz318d Qz318b Qz3197 Qz1a3 Qz5 Qz67b Qz9fd Qz100d Qz1d Qz9ec Qz6b7.
Import Qz2292.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz33f7 Qz3260 Qz30fd Qz333a Qz18f8 Qz18a4 Qz189c Qzd68 Qzd62 Qz21b1 Qz50 Qz1cc2.

Theorem registered_load_at_get input ctxt s0 k lower sys h bs pl rows n bo arr tx log buf msg fence first ev kb
ws cache prior kbuf address lo items addr base cm cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let P:=fun x=>load_prior x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->88<=w2n ws ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word addr ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->cache_record_gaps bs tx msg cache ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->cache_clear_of sel h ->P h ->
forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
P x ->G x ->covered_reads dir (w2n arr+128) (w2n tx) sel x ->G z.
Proof.
intros builder G P D start Sys At U Pair Work WS Low Cut Safe Ptr Cell M Ev Fr Kb Fit All Order Loc
Early Bounds Room Sub Incl Clear (_ & (_ & Ch) & _) x z site args body ls rt v Lex Here En Body (_ & Pl & _ & Read & _) Rx Covered.
pose proof(proj2(sload_before_get h x (fun _=>True) site args (proj1 M) Logic.I
ltac:(unfold lexical_frame_calls;intros;exact Logic.I) Lex Here))as ->.
pose proof(sload_located_target h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(sload_address_entry x addr args body ls rt (lreach_code _ _ _ _ (proj1 M)Lex) Target Here En)as(-> & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Hit.
destruct(placed_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place & Prefix).
refine(registered_current_storage input ctxt s0 k lower sys c z bs pl rows n bo arr tx log buf msg fence first kb addr ws cache v
cell dir floor packet stop owns sel D (All _ _ Hit) Early Bounds Room Low Sys (reached_trans _ _ _ _ _ _ At Hit)
U Pair Work WS Prefix Place Loc Order (readable_block_frame x c bs addr eq_refl Read) Arg Sub
(covered_same _ _ _ _ x c eq_refl Covered) _ Incl
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx) Body Cut).
intros w q L;destruct(live_cache_unique c ws cache w q (proj1 Prefix) L)as(-> & ->).
exact(Clear ws cache (proj1 Ch)).
Qed.
End Qz3405.

Module Qz3406.
Import Qz45b.
Import Qz6b0 Qz3159 Qz314f Qz3151 Qzd6b Qz3150 Qz13e9.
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
Import Qz21e4 Qz2192 Qz248f Qz242d Qz1d6e Qz1f42 Qzdb Qz3 Qz2f5 Qz2e5e Qz2e6d Qz2e6c Qz160b Qz13d6 Qz1b19 Qz1a85 Qz1bf Qze5 Qz113c Qz22 Qz99a Qz1ba9 Qz1baa Qzd57 Qz1f25 Qz1f28 Qz2e59 Qzf1e Qz17 Qz2ff Qz60f Qz9e5 Qz7e Qz12f9 Qz50 Qz51 Qz2e71 Qz318d Qz318e Qz3198 Qz2ec6 Qz3060 Qz30f3 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz6b7 Qz162 Qz189c.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz30ef Qz30ee Qz3404 Qz3405 Qz3260 Qz30fd Qz318b Qz333a Qz18f8 Qz18a4 Qzd68 Qzd62 Qz2192 Qz3313.

Theorem registered_load_dispatch input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l a b
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->placed_frame_buffer s ev ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
w2n(block_key_address bs)+64<=w2n log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,sel p len ->owns p len) ->cache_clear_of sel s ->covered_reads dir (w2n arr+128) (w2n tx) sel s ->
forall g y r,reached frame_dispatch_call s (function_body guestFn_op_sload) g ->state_frame g=state_frame s ->
evaluate(function_body guestFn_op_sload,g)=(r,y) ->finish_or_error r ->G g ->qbb g ev rec y /\G y.
Proof.
intros builder G D start Site Fetch Run X Fr Gap L U P Time Buf (Owner & _ & _ & address & lo & prior & _ & State & Fl & _) Links Target Buffer Bounds Room Sub Incl Clear Cover g y r Hit E Act Flow Init.
pose proof Bounds as(Before & JB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(Early:w2n(block_key_address bs)+64<=w2n arr+128)by lia.
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior State Fl)as(items & Rows & _).
destruct(receipt_load_from_owner input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head & _).
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)
as(_ & ws & cache & WS & Work & Floor & Loc & Placed & Prefix & _).
assert(Pl:placed_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first)by exact(conj Placed Prefix).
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
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
assert(Re:remaining_links s tx)by(split;apply Marks;cbn;tauto).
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
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.

assert(Pg:load_prior g bs pl rows n bo arr tx log builder msg fence first ws cache kb first (n2w 0) address lo items addr hp).
{ refine(conj (rows_frame_step s g bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After E Rows)
(conj (placed_frame_eq s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(conj (proj2(call_records_frame s g tx msg E) Re)(conj (readable_block_frame s g bs addr E Read)_)))).
exists hp;split;[change(heap_ptr_at(state_frame g)hp);now rewrite E|lia]. }
refine(registered_load_body g y bs pl rows n bo arr tx log buf msg fence first ev rec kb a b r
ws cache first (n2w 0) address lo items addr hp cell dir floor packet stop owns sel Sub Room Bounds Incl Early Init
(covered_same _ _ _ _ s g E Cover) ltac:(lia) ltac:(lia) Before Buffer After Loc Pg Mg Rg
(proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order Fg _ Q Act Flow).
refine(registered_load_at_get input ctxt s0 k lower s g bs pl rows n bo arr tx log buf msg fence first ev kb
ws cache first (n2w 0) address lo items addr hp cm cell dir floor packet stop owns sel D Site Hit U P Work WS ltac:(lia)
_ Safe _ _ Mg (proj1(proj1(proj1(proj1 Q)))) Fr Kg _ Sg Order Loc Early Bounds Room Sub Incl
(cache_clear_frame sel s g E Clear) Pg).
- rewrite Run;exact Time.
- change(gas_cell(state_frame g)ev 112=Word cm);rewrite E;exact Ptr.
- change(gas_cell(state_frame g)cm 32=Word addr);rewrite E;exact Cell.
- change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End Qz3406.

Module Qz3407.
Import Qz3 Qzdb Qz1.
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
Import Qz242d Qz2480 Qz2ee2 Qz13d6 Qz13ce Qz436 Qz1bf Qze5 Qz1cb4 Qz1cb1 Qz22 Qz1192 Qz1bed Qz2ed3 Qz17 Qz946 Qz90 Qz2ff Qz2f0b Qz2ee1 Qz2f0a Qz60f Qz7e Qz51 Qz334c Qz2e67 Qz2e6a Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz2f8c Qz1d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3344 Qz3345 Qz3346 Qz30d3 Qzd6b Qzd68 Qzd62 Qz18a4 Qz189c Qz1830 Qz333a Qz2e8f Qz13e8 Qz13e9 Qz9ec Qz2640 Qzef9 Qz45b Qz18f8 Qz50 Qz13ce.

Section Self.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.

Theorem registered_selfbalance input ctxt s0 k lower (h t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
under_output start (function_body guestFn_op_selfbalance) h ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
executing_stack_state h ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
G h ->evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
executing_stack_state t ev rec /\G t.
Proof.
intros D start builder U P (out & Init & Path) Nib SpongePl Pl (BL & LB & BA & AT & AF) GapKey St Fr Gap Ix T Rh Body Good Low.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & CapEnd & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }

refine(selfbalance_fee_body _ h h t ev cm target r
(fun x=>executing_stack_state x ev rec /\G x) (reached_root _ _) Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q))) _ _ _ (conj St Rh) Body Good).
- intros x y Eq (Stx & Rx);split.
+ change(executing_stack_state(state_frame y)ev rec);now rewrite Eq.
+ exact(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x y Eq Rx).
- intros stmt x y o fuel Check Mx (Stx & Rx) Step Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr (proj1 Stx) Step Flow)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & _ & Bt & _).
split.
+ assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(below_slot x ev rec _ Fr Gap Stx L)as(Clear & _ & Cell).
exact(proj1(phrase_cell stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+ pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & H & _ & Max & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H _ _ Rx).
* intros i I;apply Keys;apply in_or_app;now right.
* intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
- intros en z v Site (mid & Fee & Eq) Arg Q Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1 St)) Fr Fee Eq)as Outer.
pose proof Outer as(Dom & B & Keys & Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first (proj1 Ix) Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & SpBound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Body Get)as Time.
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

split;[exact Stack|].
assert(O:under_output start (function_body guestFn_get_account) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
destruct(readable_key_regions bs tx msg fence first h en target Pass Key)as[Sep|Created].
+ refine(linked_getter_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia) ltac:(lia) O Hit Get ltac:(lia) Room Cover Arg _ (proj1(proj2 Q))(proj2(proj2 Q))).
intros call dst R L Slot.
exact(separated_account_query call bs pl rows n bo arr tx log builder msg fence first dst target
(runtime_subset call bs tx msg fence first _ owns R (fun p len H=>Cover p len(or_introl H))) L GapKey Slot Sep).
+ exact(created_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia) ltac:(lia) O Hit Get ltac:(lia) Room Cover Arg Created (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End Qz3407.

Module Qz3408.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d78 Qz1d81 Qz22c4 Qz1d72 Qz11a8 Qzd62 Qzdff Qzdb Qz1 Qz437 Qz93e Qz113c Qz22 Qz11f8 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qz7e Qz50 Qz334e Qz334d Qz684 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem history_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
2:{ exact(Qz334e.watch_frame h bs tx msg fence first addr l3 t F3
(Qz334e.watch_stack h bs tx msg fence first addr copy_charge u3 l3 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(Qz334e.watch_stack h bs tx msg fence first addr copy_charge u3 u4 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Logic.I W3)as W4.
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
destruct W4 as(Prev & owns & R & Tr).
destruct(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc")
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 owns R)as(Post & Keep).
split;[|exists owns;auto].
destruct Tr as(_ & ptr & len & O & Cell);exact(eq_trans(Keep ptr len addr O Cell)Prev).
Qed.
End Qz3408.

Module Qz3409.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d81 Qz1d84 Qz21ab Qz1918 Qz11a8 Qzdff Qzdb Qz3 Qz1c12 Qzf95 Qz1d83 Qz46 Qz113c Qz1bb9 Qz45b Qz1bed Qz45f Qz1c9a Qz17 Qz13a3 Qzed6 Qz1c0b Qz1aab Qz2ff Qz31f Qz7e Qz461 Qz51 Qz334e Qz2e67 Qz5 Qz1d6a Qze5f Qz1d Qz1197 Qz162 Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Lemma history_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n addr+8<=scratchStart ->read_watch o bs tx msg fence first addr x ->
read_watch o bs tx msg fence first addr t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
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
Qz7e.entry_call x(strlit "buffer_read")args p ls rt ->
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
End Qz3409.

Module Qz340a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1157 Qz1d6c Qz2235 Qz29af Qz1a59 Qzd62 Qz3 Qz1 Qz1d75 Qz436 Qz22 Qz1170 Qz116d Qz1192 Qz1155 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz50 Qz334e Qz334f Qz334c Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz1a2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem history_ext_watch input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front & owns & R & Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_getter_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge target (or_introl(or_intror(conj Hi Fit))) Kaddr
(conj RMen(conj(linked_cache_state_frame ex en _ _ eq_refl C)Idxen)) owns R addr Tr)as Kept.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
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
End Qz340a.

Module Qz340b.
Import Qz51 Qze5f Qz13e7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz21c2 Qz21c4 Qz1d71 Qz1d78 Qz1d6f Qz1d72 Qzd62 Qzdff Qz1 Qz1cad Qze7e Qz437 Qz436 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz115a Qz50 Qz334c Qz334d Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz13e9 Qz1cb2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma account_frame s t:state_frame t=state_frame s ->Ready s ->Ready t.
Proof.
intros Same (A & St);split.
- exact(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t Same A).
- exact(startup_stack_data s t ev rec (f_equal (@memory_globals _) Same) St).
Qed.

Lemma account_older (s t:S):
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
startup_stack t ev rec ->Ready s ->Ready t.
Proof.
intros M D B Keys W St ((Reg & Links & Covered) & _).
pose proof(proj1 Reg)as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
destruct(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t hp
M Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max))(conj Reg Links))as(Rt & Lt).
split;[split;[exact Rt|split;[exact Lt|]]|exact St].
pose proof Covered as(h & parts & records & zones & ix & P & Frozen & Areas).
assert(h=hp)by(unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;now injection P).
subst h.
refine(covered_step dir (w2n arr+128) (w2n tx) owns s t hp hp parts records zones ix
Covered Frozen M Ptr _ (N.le_refl _) D B _ _ _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros b len Pick a C;apply W.
destruct(Areas b len Pick)as(_ & _ & End).
unfold contained_word in C;clear -C End TL MF Fst Limit Max;lia.
Qed.

Lemma account_stack stmt s t fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow Init.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr (proj2 Init) Run Flow)as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(account_older s t M D B (fun k I=>Keys k(in_or_app _ _ _ (or_intror I))) W St Init).
Qed.

Lemma account_operand s t:mapped s ->operand_heap s t ->startup_stack t ev rec ->Ready s ->Ready t.
Proof.
intros M (G & D & B & W);apply(account_older s t M D B);[intros;now rewrite G|exact W].
Qed.

Theorem registered_account_tail input ctxt s0 k fb T chg (ext:bool) h t r lower root stack tail l (builder:Qzd62.builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1d.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->

(forall en z v aa ak,
reached fb h (account_lookup_body ext) en ->reached Qz1d.entry_call start (account_lookup_body ext) en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z) ->
Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Final & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(account_operand h t Ms Done (proj1(proj1(proj2(proj2 Final)))) Init)|apply(account_frame l1 t F1)].
pose proof(account_operand h u1 Ms Keep1 (proj1(proj1(proj2(proj2 B1)))) Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(account_frame l2 l1 F2).
pose proof(account_operand u1 u2 M1 Keep2 (proj1(proj1(proj2(proj2 B2)))) Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Final & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(account_operand u2 l2 M2 Done (proj1(proj1(proj2(proj2 Final)))) Rows2)|apply(account_frame l3 l2 F3)].
pose proof(account_operand u2 u3 M2 Keep3 (proj1(proj1(proj2(proj2 B3)))) Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(account_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(account_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1d.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Ready u5).
{ split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1 Rows4)). }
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
apply(account_frame last l3 Ft).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia) Ben Kaddr Body (account_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(account_stack T u6 last 3 r Ct (path_mapped _ _ _ _ Ms Next) Fr Tail Lf
(account_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qz340b.

Module Qz340c.
Import Qzef9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d78 Qz1d81 Qz22c4 Qz1d72 Qz11a8 Qzd62 Qzdff Qzdb Qz1 Qz437 Qz93e Qz113c Qz22 Qz11f8 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qz7e Qz50 Qz334e Qz334d Qz684 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz340b.
Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Theorem registered_copy_charge input ctxt s0 k q h t r lower root stack tail l (builder:builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ready t \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ready u /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(copy_binding_cells h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;exact(conj Done(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h t Ms H (proj1(proj1(proj2(proj2 Done)))) Init)). }
pose proof(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h u3 Ms H3 (proj1(proj1(proj2(proj2 B3)))) Init)as W3.
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec l3 t F3
(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_charge u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_charge u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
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
split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1 W4)).
Qed.
End Account.
End Qz340c.

Module Qz340d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d81 Qz1d84 Qz21ab Qz1918 Qz11a8 Qzdff Qzdb Qz3 Qz1c12 Qzf95 Qz1d83 Qz46 Qz113c Qz1bb9 Qz45b Qz1bed Qz45f Qz1c9a Qz17 Qz13a3 Qzed6 Qz1c0b Qz1aab Qz2ff Qz31f Qz7e Qz461 Qz51 Qz334e Qz2e67 Qz5 Qz1d6a Qze5f Qz1d Qz1197 Qz162 Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz340b Qzef9 Qz13e5 Qz2f5 Qz13e7.
Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma registered_copy_expand (start x t o:S) root stack tail l (builder:Qzd62.builder_region) a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ready x ->Ready t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).

intros W;refine(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be _ Low (proj1 Sz) W).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
Qed.
End Account.
End Qz340d.

Module Qz340e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d81 Qz1d84 Qz21ab Qz1918 Qz11a8 Qzdff Qzdb Qz3 Qz1c12 Qzf95 Qz1d83 Qz46 Qz113c Qz1bb9 Qz45b Qz1bed Qz45f Qz1c9a Qz17 Qz13a3 Qzed6 Qz1c0b Qz1aab Qz2ff Qz31f Qz7e Qz461 Qz51 Qz334e Qz2e67 Qz5 Qz1d6a Qze5f Qz1d Qz1197 Qz162 Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import HostMemory.
Import Qz340b Qzef9 Qz1f11 Qz1233 Qz100d Qz466 Qz461.
Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Context (h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Definition copy_end_ready (x:S):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\Ready x.
Lemma registered_buffer_end (x z:S) args p ls rt r:
mapped x ->copy_end_ready x ->copy_span x ev args ->
Qz7e.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros Mx (J & Buf & Cell) Span En Body Flow;pose proof(proj1 Mx)as Cy.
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
- exact(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x z Mx D B ltac:(intros;now rewrite G) Low (proj1(proj1(proj1 Jz))) Cell).
Qed.

Lemma registered_copy_end (x z:S) r:
mapped x ->copy_end_ready x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H (I & Fp & K);pose proof(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t Ms D H ltac:(intros;now rewrite (f_equal snd E:globals t=globals s)) ltac:(intros;now rewrite (f_equal fst E:memory t=memory s)) (proj1(proj1(proj1 It))) K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).

assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u /\P u /\memory_globals y=memory_globals u /\memaddrs y=memaddrs u /\be y=be u).
assert(Shift:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0 (w & Mw & Pw & Ew & Dw & Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u (w & Mw & Pw & Ew & Dw & Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I & Fp & K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(mapped_preserved _ _ _ _ Body Mu)|split;[|auto]].
exact(registered_buffer_end u y args p ls rt o Mu
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->launch_flow r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(checked_effects_sound copy_guard x Lift Shift Allow Calls M copy_guard Check x o t
(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl))))) E Flow). }
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End Qz340e.

Module Qz340f.
Import Qz3352 Qz1d76 Qz340a Qzc77 Qz18f8 Qzdfe Qz9ec.
Import Qz30d3.
Import Qz51 Qze5f Qz13e7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz21c2 Qz21c4 Qz1d71 Qz1d78 Qz1d6f Qz1d72 Qzd62 Qzdff Qz1 Qz1cad Qze7e Qz437 Qz436 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz115a Qz50 Qz334c Qz334d Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz13e9 Qz1cb2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.

Import Qz3344 Qz1cb4 Qz390 Qz2a5 Qzd6b Qzd68 Qz1830 Qz18be Qz436 Qz22 Qz3.
Local Abbreviation getter:=(function_body guestFn_ext_code_of).

Example external_index_key:call_global_check(builder_index_name false)
(enabled(checked_keys(builder_index_name false)))getter=true.
Proof. vm_compute;reflexivity. Qed.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.

Theorem ready_external_lookup input ctxt s0 k lower h root stack tail l aa ak en z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start getter en ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached Qz1d.entry_call start getter en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early O Room Sub Site Time Ben Kaddr Body ((Reg & Links & Covered) & St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).


destruct(registered_ext_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P Time Nib Sponge Pl Early Kaddr Hi Fit Body (conj Reg Links))as(Rz & Lz).
destruct Ix as(RM & Cache & Idx).
pose proof(proj1 Order)as Above.
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp & parts & records & zones & ix & Ptr & Frozen & Areas).
pose proof(proj1 Reg)as(h0 & os & fs & wm & H & _ & Max & _).
assert(h0=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(returning_marked_heap_floor getter en z (w2n hp) v (proj1 M) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max))) Body)
as(top & End & Grow & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(covered_step dir (w2n arr+128) (w2n tx) owns en z hp top parts records zones ix
Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+ destruct Frozen as(_ & (_ & Name & _) & _).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? & _ & (_ & NameZ & _) & _).
now rewrite Name,NameZ.
+ exact(full_globals_sound _ _ (checked_keys_sound _) _ external_index_key en z _ (proj1 M) Body).
+ intros b len Pick a C.
destruct(Areas b len Pick)as(Own & Low & _).

pose proof C as(LowA & _).
refine(proj1(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first _ D
Site U P Time ltac:(lia) RM Cache Idx Order Kaddr Hi Fit Body en a ltac:(lia) _)).
split;[reflexivity|exists owns;split;[exact(proj1 Reg)|split;[lia|exists b,len;auto]]].
- pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first _ D
Site U P Time ltac:(lia) N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End Qz340f.

Module Qz3410.
Import Qz30d3.
Import Qz51 Qze5f Qz13e7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz21c2 Qz21c4 Qz1d71 Qz1d78 Qz1d6f Qz1d72 Qzd62 Qzdff Qz1 Qz1cad Qze7e Qz437 Qz436 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz115a Qz50 Qz334c Qz334d Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz13e9 Qz1cb2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.

Import Qz3344 Qz1cb4 Qz390 Qz2a5 Qzd6b Qzd68 Qz1830 Qz18be Qz436 Qz22 Qz3.
Local Abbreviation getter:=(function_body guestFn_get_account).

Example getter_index_key:call_global_check(builder_index_name false)
(enabled(checked_keys(builder_index_name false)))getter=true.
Proof. vm_compute;reflexivity. Qed.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.

Theorem ready_balance_getter input ctxt s0 k lower h root stack tail l aa ak en z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n bs<=w2n arr+128 ->
under_output start getter en ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached Qz1d.entry_call start getter en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Base O Room Sub Site Time Ben Kaddr Body ((Reg & Links & Covered) & St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

destruct(scratch_getter_links getter (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v _
D U P Nib Sponge Pl Floor Arr O Site Body Time Room Sub Kaddr Hi Fit Reg Links)as(Rz & Lz).
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp & parts & records & zones & ix & Ptr & Frozen & Areas).
pose proof(proj1 Reg)as(h0 & os & fs & wm & H & _ & Max & _).
assert(h0=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(get_account_heap_grows en z (w2n hp) v (proj1 M) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max))) Body)
as(top & End & Grow & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(covered_step dir (w2n arr+128) (w2n tx) owns en z hp top parts records zones ix
Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+ destruct Frozen as(_ & (_ & Name & _) & _).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? & _ & (_ & NameZ & _) & _).
now rewrite Name,NameZ.
+ exact(full_globals_sound _ _ (checked_keys_sound _) _ getter_index_key en z _ (proj1 M) Body).
+ intros b len Pick a C.
destruct(Areas b len Pick)as(Own & Low & _).
apply(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first
D Site U P Body Time ltac:(lia) _ (or_introl(or_intror(conj Hi Fit))) Kaddr Ix owns (proj1 Reg) a).
split;[destruct C;lia|exists b,len;auto].
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _ (proj2(proj2 Ix)) Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first sp D
Site U P Body Time N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))ltac:(lia)
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End Qz3410.

Module Qz3411.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1d6c Qz1d81 Qz1d82 Qz20c0 Qz20c5 Qz20c6 Qz1d84 Qz224a Qzd62 Qzdb Qz3 Qz1 Qz1cad Qze7e Qzf95 Qz1d76 Qz436 Qz46 Qz113c Qz22 Qz45b Qz1bed Qz1c9a Qz1f25 Qz2ed4 Qz17 Qz946 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz51 Qz334e Qz3408 Qz3409 Qz340a Qz2e67 Qz684 Qz1a3 Qz5 Qz1d Qz1197 Qz9ec Qz1a2 Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz340c Qz340d Qz340e Qzef9 Qzd62.
Import Qz340f Qz1d76 Qz18f8 Qzdfe Qz9ec.
Import Qz30d3.
Import Qz51 Qze5f Qz13e7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz21c2 Qz21c4 Qz1d71 Qz1d78 Qz1d6f Qz1d72 Qzd62 Qzdff Qz1 Qz1cad Qze7e Qz437 Qz436 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz115a Qz50 Qz334c Qz334d Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz13e9 Qz1cb2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.

Import Qz3344 Qz1cb4 Qz390 Qz2a5 Qzd6b Qzd68 Qz1830 Qz18be Qz436 Qz22 Qz3.
Import Qz3410 Qz340b Qz20bf.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.



Theorem ready_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

fb=function_body guestFn_op_extcodecopy ->copy_ready h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z0) ->finish_or_error r ->lower<=clock z0 ->Ready h ->Ready z0.
Proof.

intros D start U P Nib Sp Pl Bounds Order Early (out & Init & Path) Room Sub -> Copy Buf Bh Run Good Low Rh.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=function_body guestFn_op_extcodecopy)in *.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).

destruct(registered_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec Own Room input ctxt s0 k copy_after_warm h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(proj2 Done). }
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
pose proof(registered_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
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
assert(FnCode:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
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

pose proof(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec y en Frame WatchY)as WatchEn.
assert(O:under_output start (function_body guestFn_ext_code_of) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia) Ben Kaddr Body WatchEn)as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Copy h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }

destruct(registered_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec Own Room h root stack tail l N u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec z u eq_refl WatchZ)))
Span Tail Good)as(_ & _ & Field).
exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec fin z0 (eq_trans F Ft) Field).
Qed.
End Account.
End Qz3411.

Module Qz3412.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1d6c Qz1d81 Qz1d82 Qz20c0 Qz20c5 Qz20c6 Qz1d84 Qz224a Qzd62 Qzdb Qz3 Qz1 Qz1cad Qze7e Qzf95 Qz1d76 Qz436 Qz46 Qz113c Qz22 Qz45b Qz1bed Qz1c9a Qz1f25 Qz2ed4 Qz17 Qz946 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz51 Qz334e Qz3408 Qz3409 Qz340a Qz2e67 Qz684 Qz1a3 Qz5 Qz1d Qz1197 Qz9ec Qz1a2 Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem history_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1d.entry_call start fb h ->copy_ready h ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Hit:reached Qz1d.entry_call start copy_extend x).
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
pose proof(Qz334e.watch_frame h bs tx msg fence first addr y en Frame WatchY)as WatchEn.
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
End Qz3412.

Module Qz3413.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1d6c Qz1a59 Qz20bf Qz13d6 Qz1b19 Qz436 Qz1bf Qz22 Qz1c9a Qzf1e Qz17 Qz946 Qz13a3 Qz90 Qz11d3 Qz2ff Qz60f Qz7e Qz334e Qz2e67 Qz2e6a Qz1b90 Qz1a3 Qz5 Qz1cd2 Qz1d.
Import Qz1d76 Qz340a Qz9ec Qzdfe Qz46 Qz4b.
Import BBCopy Qzd8a Qz50 Qz113c Qz3412.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.

Theorem history_account_cell input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->copy_ready s) ->placed_frame_buffer s ev ->
reached Qz1d.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At Site)as Visit.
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
- refine(proj1(history_account_tail input ctxt s0 k _ Qz1d6c.hash_tail bal_charge false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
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
End Qz3413.

Module Qz3414.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f8b BBCopy Qz1c58 Qz21c2 Qz20c9 Qz2094 Qz1f55 Qz2eb1 Qz2e6d Qz1403 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2ecf Qzf43 Qzf Qz2a3 Qz457 Qz10 Qz1911 Qz1bec Qz7e Qz2e8d Qz2fff Qz5 Qz1fce Qzc Qz2e83 Qz2f8d Qz2f95 Qz2fa6.
Import Qz3000.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.


Import Qz1a3 Qz3001 Qz2e8e Qz13ce Qze5 Qz1d.
Definition history_dispatch_edge {F}(Live:state 64 F->Prop)(s a b:state 64 F) lower:=
exists pre pc,let y:=leave_dispatch(dec_clock pre)b pc in
Qzf43.driver_prefix s pre /\live_history Live s pre /\
enters_loop frame_guard pre=true /\evaluate(frame_iteration,dec_clock pre)=(None,y) /\
enters_loop frame_guard y=true /\lower<clock y /\
a=frame_call_state(before_selection(dec_clock pre))pc /\
eval(dec_clock pre)(gas_load(strlit "ev")0)=Some pc /\
forall j,~cleanup_step(dec_clock pre)y j.

Lemma history_dispatch_ready (start head a b:state 64 HostMemory.HostMemory) Live lower (op:word 8) byte precondition:
reached Qz1d.entry_call start driver head ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x) ->
dispatch_ready byte precondition start (lower+1) ->
history_dispatch_edge Live head a b lower ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->evaluate(frame_dispatch_call,a)=(None,b) ->
w2n op=byte ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->precondition a ev rec.
Proof.
intros Root Heads Ready (x & pc & Prefix & Past & On & Run & Again & Time & -> & Pc & NC) Site Fetch No Writer Body Byte ev rec Ex Fr Gap.
set(y:=leave_dispatch(dec_clock x)b pc)in *.
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
refine(Ready head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia)) W pc b op AS (NC j)
N1 N2 _ NK Pc (reached_trans _ _ _ _ _ _ Root Site) Body eq_refl Fetch Byte ev rec Ex Fr Gap).
intros[I _];contradiction.
Qed.
End Qz3414.

Module Qz3415.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz1 Qz1bf Qz1c5 Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz1a74 Qz18a4 Qz18a9 Qz5 Qz162 Qzde9 Qz189c Qz13e8.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import Qz2e8f Qz13c1.
Import Qz2b72 Qz3261 Qz14e7 Qz1550 Qz67b Qz9f7 Qz1757 Qz14e3 Qz14be Qz14f3 Qz9fd Qz13e7.
Import Qz30fd.
Import Qz3414 Qz3141.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Let Limit:=fun x:state 64 F=>covered_reads dir (w2n arr+128) (w2n tx) sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
history_frozen x dir (w2n tx) parts records zones index /\
(forall b len,(sel b len /\w2n arr+128<=w2n b /\w2n b+len<=w2n tx) ->
forall a,contained_word b len a ->memory y a=memory x a).

Lemma older_read_keep (x y:state 64 F) hp:
L x ->Limit x ->heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h & parts & records & zones & index & Ptr & Frozen & Span).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top & _ & _ & _ & P & _ & _ & _ & T & Fm & M & End & _).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
intros b len (_ & _ & Stop) a [Lo Hi];apply Words;lia.
Qed.

Definition history_read_sites (s:state 64 F) lower:=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->Keep a b).

Lemma read_keep_same (x y a b:state 64 F):
state_frame a=state_frame x ->state_frame b=state_frame y ->Keep a b ->Keep x y.
Proof.
intros E D (hp & parts & records & zones & index & H & Max & (h & Dir & Reads & Name & Ready) & Words).
exists hp,parts,records,zones,index.
split;[change(heap_ptr_at(state_frame x)hp);now rewrite <-E|split;[exact Max|split]].
- exists h;split;[exact(catalog_directory_same_frame a x h dir parts records zones (eq_sym E) Dir)|].
change(catalog_reads_before(state_frame x)h dir parts records zones (w2n tx) /\
FLOOKUP(globals(state_frame x))(builder_index_name false)=Some(ValWord(table_address index)) /\
instance_ready(state_frame x)h index).
rewrite <-E;auto.
- intros base len Piece addr In.
change(memory(state_frame y)addr=memory(state_frame x)addr);rewrite <-E,<-D.
exact(Words base len Piece addr In).
Qed.

Definition history_observed_step (s:state 64 F) lower :=
forall x y,Qzf43.driver_prefix s x ->live_history L s x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.

Theorem history_observed_from_sites (s:state 64 F) lower:
mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M (Finish & Other) pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,state_frame y0=state_frame x ->G x ->G y0).
{ intros x y0 E (R & W);split;[exact(registered_message_frame x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y0 E W). }
assert(Lf:forall x y0,state_frame y0=state_frame x ->L x ->L y0).
{ intros x y0 E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y0)ev rec);now rewrite E]]]]. }
destruct(frame_loop_enter _ On0)as(w0 & Guard0 & NZ & Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre (dec_clock pre) eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ assert(Origin:payment_origin L s mid (lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).
refine(read_keep_same pre (leave_local (dec_clock pre) fin (strlit "done")) mid fin Frame eq_refl (Finish mid fin Site Done End Cut Origin
(Lf pre mid Frame Old) (Lf (leave_local (dec_clock pre) fin (strlit "done")) fin eq_refl Next) (covered_same dir (w2n arr+128) (w2n tx) sel pre mid Frame Bound))).
+ set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin L s a (lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
refine(read_keep_same pre (leave_dispatch (dec_clock pre) out pc) a out eq_refl eq_refl _).
destruct(classic(priced_stack_at a op))as[Test|No].
* pose proof La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
exact(older_read_keep a out hp La (covered_same dir (w2n arr+128) (w2n tx) sel pre a eq_refl Bound) Ptr Max W).
* assert(Edge0:history_dispatch_edge L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La (Lf (leave_dispatch (dec_clock pre) out pc) out eq_refl Next)
(covered_same dir (w2n arr+128) (w2n tx) sel pre a eq_refl Bound)).
Qed.
(* The directory and the prior block storage share one write analysis. *)
Theorem history_reads_from_sites (s:state 64 F) lower:
mapped s ->history_read_sites s lower ->history_read_writes L s dir (w2n tx) lower (w2n arr+128) sel.
Proof.
intros M Sites x y Prefix Past On Run Next Time A B Bound.
destruct(history_observed_from_sites s lower M Sites x y Prefix Past On Run Next Time A B Bound)
as(hp & _ & _ & _ & _ & H & Cap & _ & Words).
destruct Bound as(h & ps & rs & zs & ix & Ptr & Frozen & Cover).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,ps,rs,zs,ix;refine(conj H(conj Cap(conj Frozen _))).
intros b len Piece;exact(Words b len(Cover b len Piece)).
Qed.

Theorem history_observed_prefix (s:state 64 F) lower:
mapped s ->history_read_sites s lower ->Limit s ->
forall x,live_history L s x ->enters_loop frame_guard x=true ->lower<clock x ->
forall b len,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->
forall p,contained_word b len p ->memory x p=memory s p.
Proof.
intros M Sites Seed x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(history_live_limit L s dir (w2n tx) lower (w2n arr+128) sel M Seed
(history_reads_from_sites s lower M Sites) a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A (B Next) Bound)
as(hp & _ & _ & _ & _ & _ & _ & _ & Words).
exact(eq_trans(Words b len(conj Pick(conj Low High)) p Cell)(IH On ltac:(lia) b len Pick Low High p Cell)).
Qed.
End Driver.
End Qz3415.

Module Qz3416.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz1 Qz1bf Qz1c5 Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz1a74 Qz18a4 Qz18a9 Qz5 Qz162 Qzde9 Qz189c Qz13e8.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import Qz2e8f Qz13c1.
Import Qz2b72 Qz3261 Qz14e7 Qz1550 Qz67b Qz9f7 Qz1757 Qz14e3 Qz14be Qz14f3 Qz9fd Qz13e7.
Import SourceSemantics.
Import HostMemory.
Import Qz3415 Qzc2d Qz14e9 Qz18f8 Qz1bae Qz2177 Qz217c Qz2095 Qz1d Qzd2f.
Import Qzdf9 Qz1502 Qz2f5 Qz99a Qz1703 Qz1baa Qz9ec Qz6b7 Qz1c57 Qzc6c.
Import Qz30fd.
Import Qz3414 Qz3141.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Let Limit:=fun x:state 64 F=>covered_reads dir (w2n arr+128) (w2n tx) sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
history_frozen x dir (w2n tx) parts records zones index /\
(forall b len,(sel b len /\w2n arr+128<=w2n b /\w2n b+len<=w2n tx) ->
forall a,contained_word b len a ->memory y a=memory x a).


Lemma band_read_keep (x y:state 64 F):
L x ->Limit x ->w2n arr+128<=floor ->
(forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live (hp & parts & records & zones & index & H & Frozen & Span) _ Words.
pose proof(proj1(proj1(proj1 Live)))as(h & os & fs & ws0 & Ptr & _ & Max & _).
assert(h=hp)by(unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a [Lo Hi];destruct Q as(_ & Base & End);apply Words;lia.
Qed.
End Driver.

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

Definition history_writer_sites (s:state 64 HostMemory.HostMemory) lower:=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->read_case(w2n op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->Keep a b).


Theorem history_reads_from_writers input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start driver s ->
digit_workspace_before start pl ->w2n pl<=w2n arr+128 ->w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
history_writer_sites s lower ->history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Digit Pl KeyEnd (Bl & End & Gap & Arr & Floor) (Fin & Writers).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg & _) & _) & Stack).
destruct Reg as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & LimitHp & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(classic(read_arithmetic op))as[Ar|Ar].
{ destruct(arithmetic_interval input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_ & _ & _ & _ & W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
destruct(ancestor_sparse_dispatch start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia) Call)
as(_ & _ & W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp (pending_read_byte a op Ar Hash Temp No) Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k a b ev rec kb(block_key_address bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia) ltac:(lia) Call)as(_ & _ & W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[unfold tload_keep;lia|lia].
Qed.
End History.
End Qz3416.

Module Qz3417.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz1 Qz1bf Qz1c5 Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz1a74 Qz18a4 Qz18a9 Qz5 Qz162 Qzde9 Qz189c Qz13e8.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import Qz2e8f Qz13c1.
Import Qz2b72 Qz3261 Qz14e7 Qz1550 Qz67b Qz9f7 Qz1757 Qz14e3 Qz14be Qz14f3 Qz9fd Qz13e7.
Import SourceSemantics.
Import HostMemory.
Import Qz3415 Qzc2d Qz14e9 Qz18f8 Qz1bae Qz2177 Qz217c Qz2095 Qz1d Qzd2f.
Import Qz3416 Qz30e2 Qz20c9 Qz2094 Qz1f55 Qz3024 BBCopy Qz1414 Qz30e8 Qz60f Qz436 Qzd8a Qz22 Qz1bbf.
Import Qz2f8b Qz2ec8 Qz2ec9 Qz1f59 Qzdb Qz1b3c Qz46 Qz2e3 Qz1c41 Qz30e7 Qz2ea3 Qz13ce Qz437 Qz13a3 Qz113c Qz5f Qz62f Qz1b19 Qz20b3.
Import Qz30fd.
Import Qz3414 Qz3141.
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

Definition history_mutation_sites (s:state 64 HostMemory.HostMemory) lower:=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->Limit a ->Keep a b) /\
(forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->Keep a b).



(* The prefix carries both placement and the metered range evidence.
   The same interval handles all non-writer cases, including zero lengths. *)
Theorem history_memory_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n sponge_frontier<=w2n arr+128 ->w2n arr+128<=floor ->
payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
history_mutation_sites head lower ->
history_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads (Finish & Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)log_bytes))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & _) &
((_ & Full) & Floors & _) & _).
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l & Inv) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Logs:watched_logs(state_frame a)ev rec l)by(rewrite Eq;exact(watched_logs_start pre ev rec tail l Fr Inv)).
pose proof(packet_log_target pre a ev msg rec l (f_equal (@memory 64 _) Eq)
(Floors ev rec tail Chain ev rec (or_introl eq_refl)) Logs)as After.
pose proof(proj1(payment_dispatch_ranges start a pre (proj1 M) Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_intror InLog)))))as Copy.
pose proof(consumer_arenas start pre frame_loop lower M (declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix)) ltac:(lia))as A.
assert(Arena:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Eq).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Bf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _).
change(w2n hp<=scratchStart)in Max.
assert(Storage:frame_log_storage a ev l hp (fun x=>w2n x+8<=w2n tx)).
{ change(watched_logs a ev rec l)in Logs.
destruct Logs as((_ & l' & data & n0 & cap & Slot & Vec & Min & High & Pos & Fit & End & _) & _ & Addr).
rewrite Addr in Slot;injection Slot as <-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases (w2n data) scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr (proj1 Vec) Heap);lia. }
destruct(watched_log_footprint start a b ev rec l (w2n op) hp _ Storage M Site Range Fetch
(path_mapped _ _ _ _ M Site) Fr Gap Entry Logs Bf Arena Copy E)as(_ & _ & _ & W & _).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;exact(W x Hi). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(payment_dispatch_ranges start a pre (proj1 M) (reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_introl Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _) & _) & _) & Stack).
destruct(payment_memory_interval input ctxt s0 k head pre a b lower (w2n op) hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_ & _ & W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End Qz3417.

Module Qz3418.
Import Qzf0b.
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
Import Qz2f8b Qz18a0 Qz2094 Qz2095 Qzd62 Qz1 Qz18f8 Qz14e7 Qz13ce Qz1bf Qz1c5 Qz1c6 Qzd57 Qzf Qz2a3 Qz13a3 Qz1911 Qzef9 Qz7e Qz50 Qz2b72 Qz3417 Qz30fc Qz2e8f Qz30e8 Qz2e8e Qz2e76 Qz30cc Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162 Qz189c Qz4b.
Import Qz30fd.
Import Qz2640.
Import Qz3414 Qz3141.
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
(forall c len,sel c len ->owns c len) ->reached Qz1d.entry_call start driver head ->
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
End Qz3418.

Module Qz3419.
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
Import Qz242d Qz2480 Qz2ee2 Qz13d6 Qz13ce Qz436 Qz1bf Qze5 Qz1cb4 Qz1cb1 Qz22 Qz1192 Qz1bed Qz2ed3 Qz17 Qz946 Qz90 Qz2ff Qz2f0b Qz2ee1 Qz2f0a Qz60f Qz7e Qz51 Qz334c Qz2e67 Qz2e6a Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz2f8c Qz1d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_selfbalance_cell input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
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
End Qz3419.

Module Qz341a.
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
Import Qz2f8b Qz18a0 Qz2094 Qz2095 Qz242d Qzd62 Qzdb Qz1 Qz18f8 Qz14e7 Qz13ce Qz436 Qz1bf Qz1c5 Qz1c6 Qz2e3 Qzd8a Qz190c Qzf Qz2a3 Qz13a3 Qz60f Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz2b72 Qz30fd Qz3418 Qz3419 Qz2e8f Qz30e8 Qz2e8e Qz3060 Qz302c Qz3031 Qz3033 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz9ec Qz162 Qz189c Qz4b.
Import Qz3414 Qz3141.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall c len,sel c len ->owns c len) ->reached Qz1d.entry_call start driver head ->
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
End Qz341a.

Module Qz341b.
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
Import Qzd6b Qz2485 Qz1cc3 Qz1ef2 Qz1cc4 Qz1a59 Qz1d93 Qz1d94 Qz2107 Qz1cc2 Qz3 Qz2e5e Qz2e62 Qz13ce Qz16f6 Qz1bf Qze5 Qz22 Qz1ba9 Qz1baa Qz1688 Qz1f25 Qzf1e Qz17 Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz50 Qz51 Qz2e71 Qz3260 Qz33fb Qz2e78 Qz2e7a Qz1a3 Qz5 Qz67b Qz100d Qz1d Qz162.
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
Qz7e.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lower<=clock z ->qbb g ev rec x ->Pass g x ->history_load_words x z bs tx msg fence first sel.

Theorem dispatch_history_reads input ctxt s0 k lower sys ev rec (sel:word 64->N->Prop) bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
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
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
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
destruct(Qz1d93.sload_calls_cached h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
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
End Qz341b.

Module Qz341c.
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
Import Qz1a59 Qz3 Qz2f5 Qz2e5e Qz2e6d Qz2e6c Qz13d6 Qz1b19 Qz1bf Qze5 Qz113c Qz22 Qz99a Qz1ba9 Qz1baa Qz1f25 Qz1f28 Qzf1e Qz17 Qz946 Qz2ff Qz60f Qz9e5 Qz31f Qz7e Qz51 Qz2e71 Qz3260 Qz33fb Qz341b Qz2ec6 Qz2e67 Qz2e6a Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Theorem history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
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
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz341c.

Module Qz341d.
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
Import Qzd6b Qz1ace Qz21c2 Qz1ef2 Qz21e4 Qz21b1 Qz20fd Qz248f Qz242d Qz1a59 Qz2640 Qz2161 Qz1d6e Qz1cc2 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2e5e Qz2e62 Qz13d6 Qz1b19 Qz436 Qz1f52 Qz1bf Qze5 Qzd8a Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz1bed Qz1f28 Qzf1e Qz17 Qz946 Qz2ff Qz2ea9 Qz60f Qz31f Qz7e Qz115a Qz50 Qz51 Qz2eb5 Qz2e71 Qz31ae Qz3060 Qz2eb0 Qz2eb2 Qz2ea0 Qz30ef Qz30f1 Qz3115 Qz31a8 Qz313b Qz31b6 Qz31b7 Qz31bd Qz30c4 Qz31ab Qz31bf Qz2ec3 Qz1b90 Qz1a3 Qzd6c Qzf0b Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz2e83 Qz6b0 Qz189c.
Import Qz313d Qz31c0.
Import Qz33fa Qz33f8 Qz33e1 Qz33fc Qz33fd Qz33fe Qz3260 Qz67b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_store_dispatch_region input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames (sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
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
Qz7e.entry_call x(strlit "set_storage")args body ls rt ->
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
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz341d.

Module Qz341e.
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
Import Qz454 Qz455 Qz1 Qz18f8 Qz14e7 Qz1972 Qz44c Qz1c5 Qz17 Qz7e Qz2b72 Qz3264 Qz30fd Qz30ef Qz2c3 Qz5 Qz67b Qz9fd Qz162 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Finish.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words (a b:state 64 F) frames:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
(forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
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
End Qz341e.

Module Qz341f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qzedd Qzed7 Qz464 Qz1f13 Qz1d80 Qz1d6f Qz1f11 Qz1d6e Qz1d95 Qz1f10 Qz1d98 Qz1f34 Qz1d97 Qzd62 Qzdb Qz3 Qz2a5 Qz16f5 Qz1a85 Qz46 Qze5 Qz1688 Qzd57 Qz45b Qz1017 Qz17 Qzdfe Qz1bdc Qz944 Qz2ff Qz945 Qz1242 Qzef9 Qz7e Qz51 Qz3151 Qz3179 Qz3178 Qz314f Qz1233 Qz1950 Qz1a3 Qz5 Qz67b Qz13ac Qz100d Qz1d Qz13e9 Qz9ec Qz6b7 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz333a Qz333b Qz18a4 Qz189c Qz18f8 Qzd68 Qz2e8f Qz1a73 Qz1916 Qz2640 Qz1704 Qz16ff Qzd6c Qz50.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Theorem registered_tstore (start h t:state 64 F) ev rec kb r:
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_op_tstore)h ->
frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->creation_journal_names h log ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
startup_stack h ev rec ->G h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
G t /\startup_stack t ev rec.
Proof.
intros builder M0 Site Fr Gap Kb Low Kgap KeyGap (J & Cap) Sk Order Live Init Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Bounds as(Before & JB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(Fit:w2n kb+32<=scratchStart).
{ pose proof(proj1(proj1 Init))as(hp & _ & _ & _ & _ & _ & Max & Bl & Tl & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max;lia. }
assert(R:runtime_message_tables h bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_subset h bs tx msg fence first _ owns (proj1(proj1 Init)) (fun b len A=>Cover b len(or_introl A)))).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low Kgap)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ R Apart))as Rh.
pose proof(proj1 Live)as Ev.
assert(Owned:owns packet bytes)by(exact(Cover _ _ (or_intror(conj eq_refl eq_refl)))).
set(P:=fun x=>G x /\startup_stack x ev rec).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & Current).
split;[|exact(startup_stack_data x y ev rec E Current)].
pose proof(proj1(proj1 Rx))as(top & _ & _ & _ & Ptr & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y top
Mx Owned Room D B Ptr _ _ Rx);intros;injection E as Mem Gl;[now rewrite Gl|now rewrite Mem]. }
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Init Live) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).

split;[|exact StackZ].
pose proof(proj1(proj1 Rx))as(top & _ & _ & _ & Ptr & _ & Lim & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z top
(path_mapped _ _ _ _ M At) Owned Room D B Ptr (fun k I=>Keys k(List.in_or_app _ _ _ (or_intror I))) _ Rx).
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(Gl & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).

split.
+ assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & _).
split.
* refine(registered_heap_above x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n bs)
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (proj1 Rx) Prefix (N.le_refl _) ltac:(lia) ltac:(lia) _ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
* assert(show_fence:w2n fence<=w2n hp)by lia. refine(payment_links_window x z bs tx msg fence first hp hp owns hp 0 (w2n bs)
(proj1(proj1 Rx)) H _ (N.le_refl _) (or_introl (show_fence)) (or_intror eq_refl) _ _ D B (N.le_refl _) (or_intror Prefix) _ (proj2 Rx)).
-- unfold heap_ptr_at;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
+ apply(transient_stack x z ev rec Fr Current);[intros k _;now rewrite Gl|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & Gl).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
pose proof(transient_stack x z ev rec Fr Current (transient_frame_keys x z args b ls rt o C En Body)
(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.

split;[|exact End].
refine(registered_transient bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start en z ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap ltac:(rewrite Gl;exact Sk) So _ (transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x en eq_refl Rx) Body).
unfold creation_journal_names;rewrite Gl;exact(conj J Cap).
Qed.
End Driver.
End Qz341f.

Module Qz3420.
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

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_handler_writers(start s:state 64 HostMemory.HostMemory)lower :=
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->writer_input bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)packet_writers ->
forall wide:word 64->N->Prop,(wide=owns \/payment_light_writer a(w2n op) \/List.In(w2n op)launch_bytes) ->
(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).

Lemma history_handler_sites start s lower:
mapped s ->history_handler_writers start s lower ->
writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros M Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
exact(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower
(path_mapped _ _ _ _ M At) Writer
(Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl)).
Qed.
End Driver.
End Qz3420.

Module Qz3421.
Import Qzd68 Qz1a3.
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

Import Qz2e5e Qz1ba9 Qz1baa Qz341f Qz3420 Qz33ac Qz16ff Qz3143 Qz1d Qze5 Qz9ec Qzd57 Qz50 Qz12c7.
Import SourceSemantics.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_after_tstore(start s:state 64 HostMemory.HostMemory)lower :=
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->writer_input bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)packet_writers ->w2n op<>93 ->
forall wide:word 64->N->Prop,(wide=owns \/payment_light_writer a(w2n op) \/List.In(w2n op)launch_bytes) ->
(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).


Theorem history_tstore_handler input ctxt s0 k head lower stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start driver head ->
bytes=w2n stop-w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
history_after_tstore start head lower ->
history_handler_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root Size Base Room Bounds Journal Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
destruct(N.eq_dec(w2n op)93)as[Byte|Ne].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Origin as(pre & Past & On & Cut & Same & Hist & _).
pose proof(Journal pre(buffer_prefix_reached head pre Past))as Names.
assert(J:creation_journal_names a log)by(unfold creation_journal_names;rewrite(f_equal globals Same:globals a=globals pre);exact Names).
pose proof(proj1(proj1(proj1 Live)))as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k a _ _ D Site (reached_root _ _))as(bs0 & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(dispatch_key_gap input ctxt s0 k a bs tx log D M Site Bs Ts (proj1 J) BT)as KeyGap.
unfold payment_handler;rewrite Byte;cbn[writer_callee];cbv zeta.
intros ls rt r z Enter Call Run Flow Cost (Reg & ev & rec & Fr & Small & Gap & Stack).
assert(Name:ep_bodyof(strlit "op_tstore")=function_body guestFn_op_tstore)by(vm_compute;reflexivity).
rewrite Name in Call,Run.
unfold L,G in *;rewrite Size in Reg|-*.
destruct(registered_tstore bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p len R=>Incl p len(Base p len R)) Room Bounds start _ z ev rec kb r M
(reached_trans _ _ _ _ _ _ Site Call) Fr Gap Key Lo Hi KeyGap J K0 Order Stack Reg Run Flow)as(Result & End).
exact(conj Result(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap End)))))).
Qed.
End Driver.
End Qz3421.

Module Qz3422.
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

Import Qz1be6 Qz1f59 Qz1f5a Qz1d80 Qz1d7f Qz20ab Qzdb Qz3 Qz1 Qz1403 Qz13d6 Qz1b19 Qzfad Qz1bf Qz46 Qze5 Qzd8a Qz113c Qz45b Qz45f Qz1c23 Qz1c26 Qz1c16 Qz17 Qz13a3 Qz90 Qz20ac Qz7e Qz461 Qz50 Qz51 Qz40a Qz1919 Qz1a3 Qz5 Qz1d Qz2d4 Qz1197 Qz5f.
Import Qz20ae Qz20af Qz20b0 Qz162 Qz4b.
Import Qz20b1 Qz1b3c Qzef9 Qz2df Qz2da Qzed0 Qz10 Qzc Qz13ce.
Import Qzf0b Qz20ad Qzd91 Qz843 Qz20b3 BBCopy Qz2ec7.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.


Import Qz2ff Qz2c47 Qz1f4f Qz13e7 Qz13e5 Qz2f5 Qz1b09 Qz1c14 Qz11fa Qz1911 Qz2b72 Qz3267 Qz30dc Qz2ec8 Qz18a4 Qz19b7 Qz170c Qz189c Qz67b.

Local Example log_directory_checks:
forallb(entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")after_builder_name (function_body guestFn_op_log)=true /\
forallb(entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name (function_body guestFn_op_log)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* Log vectors can grow into the heap. The live table layout separates
   those writes from lookup cells. The directory uses only the older
   portion of the heap, below the transaction record. *)
Section Log.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Theorem registered_log_body (start a t:state 64 F) ev rec l nt r:
mapped start ->reached Qz1d.entry_call start (function_body guestFn_op_log) a ->
has_word a(strlit "ntopics")nt ->w2n nt<=4 ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs(state_frame a)ev rec l ->
full_packet a ev rec ->gas_cell a ev 88=panSem.Word l ->
reserved_log a bs tx msg fence first ev ->
placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->
history_read_limit a dir (w2n tx) ->
evaluate((function_body guestFn_op_log),a)=(r,t) ->finish_or_error r ->G a ->G t /\driver_stack_placed t.
Proof.
intros M Site Nt Nb Fr Low Gap St Logs Full Slot Res Buf A Copy Limit Call Flow ((Group & Catalog) & Links).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Group as(hp & os & fs & wm & L).
change(owned_rollback_layout a bs tx msg fence first hp os fs wm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & LimitHp & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
pose proof(band_log_storage a ev rec l bs tx msg fence first hp owns Full Slot Res Group H)as Storage.
set(Q:=fun c=>w2n c+8<=w2n tx \/frozen_lookup a hp bs tx msg owns c)in *.
pose proof Storage as(data & count & cap & _ & Hi & _ & _ & _ & _ & _ & _ & Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c W;exact(proj1(Cells c W))).
pose proof(proj1(proj1 St))as Ev.
destruct(copy_cells a ev Buf A (Copy ev Ev))as(H32 & G64 & Gas & AlignLen & _).
assert(Aligned:len_aligned a ev)by(eexists;exact(conj H32 AlignLen)).
pose proof(log_guard_body start a ev rec l nt _ _ hp Q H Hi Below M Site Ma Fr Gap Nt Nb Ev A
(load_cell_word a ev 16) G64 Gas)as Body.
assert(Lf:launch_flow r)by(destruct r;[exact Flow|contradiction Flow]).
assert(L0:log_meter a ev rec l a).
{ split;[exact(conj St Logs)|].
split;[exact Buf|split;[exact A|split;[intros c _;reflexivity|]]].
split;[exact(conj St Aligned)|apply N.le_refl]. }
assert(Init:log_guard a ev rec l(w2n hp)Q a).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply vector_origin_start|exact Storage]. }
destruct(Body a r t(reached_root _ _)Init Call Lf)as(((Sz & _) & _ & Arena & _) & Bs & Ts & Keep & High & top & Le & _ & _ & _ & _ & Pt & Lim & _).
destruct Arena as(v & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Align & _).
unfold heap_ptr_at in Pt;rewrite Hh in Pt;injection Pt as <-.
pose proof(proj1 Sz)as Stack.
assert(Span:w2n hp<=w2n v<=w2n heap_limit)by exact(conj Le Lim).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Cold:forall c,lookup_layout_cell bs tx msg(os++fs)c ->memory t c=memory a c).
{ intros c C;apply Keep;right;exists os,fs,wm;do 4(split;[assumption|]).
destruct C as[B|[T|[Msg|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
split;[|exists ev,rec;auto].
split.
- split.
+ apply(reserved_tables_across_layout_frame a t bs tx msg fence first hp v _ Group H Hh Align Span Bs Ts Dom Byte).
intros o f w O F0 W G0 c C;apply Keep;right;exists o,f,w;auto.
+ destruct Limit as(h & parts & records & zones & D & Read).
assert(h=hp)by(pose proof(proj1 D)as P;unfold heap_ptr_at in H,P;rewrite H in P;now injection P).
subst h.
pose proof Catalog as(q & ps & rs & zs & old & fresh & ix & PtrQ & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
assert(q=hp)by(unfold heap_ptr_at in H,PtrQ;rewrite H in PtrQ;now injection PtrQ).
subst q.
destruct log_directory_checks as(C & K & I & J).
refine(frozen_cold_catalog a t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp v os fs wm (w2n tx) parts records zones ix
Ma Catalog L Cold Hh (proj1 Span)
(run_keeps_key _ _ C ((function_body guestFn_op_log),a)(proj1 Ma) K _ _ Call)
(run_keeps_key _ _ I ((function_body guestFn_op_log),a)(proj1 Ma) J _ _ Call) Dom Byte
(ex_intro _ hp(conj D(conj Read(conj Name Ready)))) _).
intros b len P c Cell;apply Keep;left.
assert(Fit:w2n b+len<=w2n tx)by(destruct P as[P|P];[exact(proj1 Read b len P)|exact(proj2 Read ix Name Ready b len P)]).
unfold contained_word in Cell;lia.
- exact(payment_cold_growth a t bs tx msg fence first hp v os fs wm owns L Cold Hh (proj1 Span)
(eq_trans Bs BG)(eq_trans Ts TG) Dom Byte Links).
Qed.
End Log.
End Qz3422.

Module Qz3423.
Import Qz1a3.
Import Qz13d6.
Import Qz1.
Import Qz3 Qz1b09 Qz46.
Import Qzf0b.
Import Qz2ea4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f8b BBCopy Qz20b0 Qz20b3 Qz20b8 Qz2380 Qz1a59 Qz1f4f Qzdb Qz13d2 Qz1b19 Qzd91 Qz1bf Qz2e3 Qz113c Qz17 Qz13a3 Qz2ff Qz1c3f Qz1c41 Qz7e Qz50 Qz51 Qz30c0 Qz2ea5 Qz2ecd Qz2ea6 Qz2ea3 Qz1b90 Qz1b0a Qz5 Qz1d Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1f59 Qz20b8 Qz1f55 Qz12c7 Qz13ce Qze5 Qzd8a Qz2b72 Qz3261 Qz3422 Qz33ac Qz90.
Import lemmas.
Import asm.
Import list.
Import extra.

Lemma log_handler_topics (a:S) (op:word 8) ls rt:
mapped a ->160<=w2n op<=164 ->
let s:=dispatch_entry a (w2w op) in
Qz7e.entry_call s(strlit "op_log")
[panLang.Op asm.Sub [Var Local(strlit "op");panLang.Const(n2w 160)]]
(function_body guestFn_op_log) ls rt ->
exists nt,has_word(set_locals ls(dec_clock s))(strlit "ntopics")nt /\w2n nt<=4.
Proof.
intros M Range s (vs & Args & Code & _).
assert(Op:has_word s(strlit "op")(n2w(w2n op)))by reflexivity.
set(args:=([panLang.Op asm.Sub [Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w (w2n op)-n2w 160:word 64)%w).
assert(Tval:w2n topics=(w2n op)-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by (change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w (w2n op):word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(bound:=(FEMPTY |+ (strlit "ntopics",ValWord topics)) : fmap mlstring(panSem.v 64)).
assert(Look:lookup_code guest_table(strlit "op_log")[ValWord topics]=Some((function_body guestFn_op_log),(bound,One))).
{ assert(Fn:FLOOKUP guest_table(strlit "op_log")=Some([(strlit "ntopics",One)],((function_body guestFn_op_log),One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide (list.LIST_REL (fun vs : mlstring*shape => eq (snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true) by (apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(extra.OPT_MMAP(eval s)args=Some vs)in Args;rewrite A in Args;injection Args as <-.
assert(Cs:code s=guest_table)by exact(proj1 M). rewrite Cs,Look in Code;injection Code as <- <-.
exists topics;split;[reflexivity|rewrite Tval;lia].
Qed.

Theorem packet_log_handler (start pre a:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (op:word 8) lower:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->state_frame a=state_frame pre ->
banked_buffer_head start pre ->packet_full_head start pre ->receipt_packet_stack pre msg ->
packet_owner pre bs tx msg fence first ->guest_arenas pre ->copy_ready a ->
history_read_limit pre dir (w2n tx) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower.
Proof.
intros M Site In Same (ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) Full Floor Own Arena Copy Limit.
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Inv) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Low.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Floor Own)
ev rec tail Chain ev rec (or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Name:writer_callee(w2n op)=(strlit "op_log",
[panLang.Op asm.Sub [Var Local(strlit "op");panLang.Const(n2w 160)]])).
{ destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. }
unfold payment_handler;rewrite Name;cbv zeta.
intros ls rt r z Entry Call Run Flow Cost (Reg & _).
assert(Body:ep_bodyof(strlit "op_log")=function_body guestFn_op_log)by(vm_compute;reflexivity).
rewrite Body in Entry,Call,Run.
destruct(log_handler_topics a op ls rt (path_mapped _ _ _ _ M Site) Range Entry)as(nt & Nt & Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Eq:state_frame en=state_frame pre)by exact Same.
refine(registered_log_body bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start en z ev rec l nt r
M (reached_trans _ _ _ _ _ _ Site Call) Nt Small Fr Low Gap _ _ _ _ (reserved_log_transfer pre en bs tx msg fence first ev Eq Res)
_ _ Copy (history_limit_same pre en dir _ Eq Limit) Run Flow Reg).
- change(executing_stack_state(state_frame en)ev rec);now rewrite Eq.
- rewrite Eq;exact(watched_logs_start pre ev rec tail l Fr Inv).
- change(Qz1b09.full_packet(state_frame en)ev rec);rewrite Eq;exact(proj1(proj1(proj2 Inv))).
- change(gas_cell(state_frame en)ev 88=panSem.Word l);rewrite Eq;exact(proj2(proj2(proj2 Inv))).
- change(placed_frame_buffer(state_frame en)ev);now rewrite Eq.
- change(guest_arenas(state_frame en));now rewrite Eq.
Qed.
End Qz3423.

Module Qz3424.
Import Qz30fd.
Import Qz3421 Qz3423 Qz62f Qz437 Qz60f.
Import Qzd68 Qz1a3.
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

Import Qz2e5e Qz1ba9 Qz1baa Qz341f Qz3420 Qz33ac Qz16ff Qz3143 Qz1d Qze5 Qz9ec Qzd57 Qz50 Qz12c7.
Import SourceSemantics.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_after_log(start s:state 64 HostMemory.HostMemory)lower :=
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->writer_input bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)packet_writers ->w2n op<>93 ->~List.In(w2n op)log_bytes ->
forall wide:word 64->N->Prop,(wide=owns \/payment_light_writer a(w2n op) \/List.In(w2n op)launch_bytes) ->
(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).


Theorem history_log_handler input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
history_after_log start head lower ->
history_after_tstore bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root U P Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl.
destruct(classic(List.In(w2n op)log_bytes))as[InLog|Outside].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl). }
destruct Origin as(pre & Past & On & Cut & Same & Hist & ((Bank & _) & (Full & Floors & Owner & _) & _) & _ & Copy & Limit & _).
pose proof(consumer_arenas start pre frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Past)) ltac:(lia))as Arena.
exact(packet_log_handler start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide op lower
M (reached_trans _ _ _ _ _ _ Root At) InLog Same Bank Full Floors Owner Arena (Copy (or_intror InLog)) (covered_limit _ _ _ _ _ Limit)).
Qed.
End Driver.
End Qz3424.

Module Qz3425.
Import Qz340f Qz1d76 Qz18f8 Qzdfe Qz9ec.
Import Qz30d3.
Import Qz51 Qze5f Qz13e7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz21c2 Qz21c4 Qz1d71 Qz1d78 Qz1d6f Qz1d72 Qzd62 Qzdff Qz1 Qz1cad Qze7e Qz437 Qz436 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz115a Qz50 Qz334c Qz334d Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz13e9 Qz1cb2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.

Import Qz3344 Qz1cb4 Qz390 Qz2a5 Qzd6b Qzd68 Qz1830 Qz18be Qz436 Qz22 Qz3.
Import Qz3410 Qz340b Qz20bf.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.


Theorem ready_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(fb=function_body guestFn_op_balance \/fb=function_body guestFn_op_extcodehash \/fb=function_body guestFn_op_extcodesize) ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z) ->finish_or_error r ->lower<=clock z ->Ready h ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early (out & Init & In) Room Sub Kind Bh Run Good Time Rh.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Core:forall en t v a b,
reached fb h (function_body guestFn_get_account) en ->
reached Qz1d.entry_call start (function_body guestFn_get_account) en ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),t) ->
Ready en ->Ready t).
{ intros en t v a b Site.
refine(ready_balance_getter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia) ltac:(lia) ltac:(lia) _ Room Sub).
exists out;exact(conj Init(Qz1a3.reached_trans _ _ _ _ _ _ In Site)). }
destruct Kind as[->|[->| ->]].
- exact(registered_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ bal_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_balance_shape (proj1 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- exact(registered_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ Qz1d6c.hash_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape (proj2 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- refine(registered_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ size_tail size_charge true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape (proj1 size_checks) (proj2 size_checks) Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time _).
intros en t v a b Site.
refine(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early _ Room Sub).
exists out;exact(conj Init(Qz1a3.reached_trans _ _ _ _ _ _ In Site)).
Qed.
End Account.
End Qz3425.

Module Qz3426.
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
Import Qz21c2 Qz1cba Qz1f40 Qz21b1 Qzd62 Qz1a85 Qz1f52 Qz50 Qz2e71 Qz30f3 Qz30ef Qz313c Qz1b90 Qz162.
Open Scope N_scope.


Import Qz313d Qz329b Qz3385 Qz3380 Qz1eef Qz1a59 Qzf0b Qz9fd Qz67b Qz9ec Qzd57 Qz18bb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The cache can move during SLOAD or SSTORE. Preserve the two intervals
   that matter at return and join the new arrays with the old packet. *)
Lemma ordinary_cache_motion (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet frames:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start s bs arr tx msg fence first packet ->
preserves_regions s t bs tx msg fence first ->
cache_motion s t ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Low BA AT MP Ws
(world & item & owns & bytes & Fence & _ & Owned & Size & Work & _ & Live & Gap & Old & Group)
Pass Motion ((w & next & Loc & Place & New & NewGroup) & Journal & _).
pose proof Live as(_ & _ & _ & _ & _ & Name & _).
pose proof New as(_ & _ & _ & _ & _ & Name' & _).
rewrite Ws,Name in Name';injection Name' as <-.
split.
{ exists world,next; exact(conj Loc(conj Place(conj New(conj (Journal _ _ New) NewGroup)))). }
pose proof Group as(hp & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
specialize(Motion hp world item next H Live New).
destruct(Pass _ Group)as(more & T & Incl).
pose proof(join_reservations t bs tx msg fence first _ _ T NewGroup)as Joined.
exists world,next,(fun b k=>more b k \/cache_ownership world next bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b k),bytes.
refine(conj (or_introl(Incl _ _ Fence)) (conj _ (conj (or_introl(Incl _ _ Owned)) (conj Size
(conj Work(conj Place(conj New(conj _ (conj _ Joined))))))))).
- intros b len Seg;exact(proj2(proj2(Loc b len Seg))).
- intros b len Seg.
assert(C:forall c k,instance_segments item c k ->segment_apart bs (w2n arr+128-w2n bs)c k).
{ intros c k Sg;specialize(Gap c k Sg);unfold segment_apart;lia. }
pose proof(Motion bs (w2n arr+128-w2n bs) Low ltac:(lia) ltac:(lia) C b len Seg)as Apart.
unfold segment_apart in Apart;lia.
- intros b len Seg Upper;split;[|right;right;right;exact Seg].
destruct(Bounds _ _ Owned)as(Plo & _ & Phi).
assert(C:forall c k,instance_segments item c k ->segment_apart packet 96 c k).
{ intros c k Sg;destruct(Gap c k Sg)as[Early|Late].
- right;lia.
- pose proof(proj1(Old c k Sg Late))as Sep;unfold segment_apart in *;lia. }
pose proof(Motion packet 96 Plo ltac:(lia) ltac:(lia) C b len Seg)as Apart.
unfold segment_apart in *;lia.
Qed.
End Qz3426.

Module Qz3427.
Import Qz33ad Qz31dd.
Import Qz2ecf Qz31db Qz2ea4 Qz2f1f.
Import Qz33ff.
Import Qz3400.
Import Qz3401 Qz473.
Import Qz3402 Qz2ecd Qz1c3f Qz20b8.
Import Qz3403.
Import Qz30ef Qz3406 Qz3260.
Import Qz2ed3 Qz3407 Qz302c Qz242d Qz67e.
Import Qz3411 Qz113c.
Import Qz1502 Qzdfe.
Import Qz45b.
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
Import Qz18a0 Qz2094 Qz2095 Qzd62 Qz1 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1bf Qz1c5 Qz1c6 Qz2e3 Qzd8a Qz190c Qzf Qz2a3 Qz13a3 Qz2ea9 Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3413 Qz2b72 Qz341a Qz2e8f Qz30e8 Qz2e8e Qz2ea6 Qz18a4 Qz18a9 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz162 Qz189c Qz4b.
Import Qz1ba9 Qz9ec.
Import Qz3024 BBCopy Qz113c.
Import Qz341c Qz3260 Qz30ef.
Import Qz341d Qz2e83 Qz242d Qz302c Qz3031 Qz3033 Qzd6b Qzf0b Qzd57 Qz3060 Qz3143 Qz22.
Import Qz341e Qz455 Qz454 Qz44c Qz2ff Qz17.
Import Qze5 Qz3414 Qz3001.
Import Qz3424 Qz3425 Qz30d3 Qz1d6c Qz1830 Qz436 Qzf23.
Import Qz30fd.
Import Qz3421 Qz3423 Qz62f Qz437 Qz60f.
Import Qzd68 Qz1a3.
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

Import Qz2e5e Qz1ba9 Qz1baa Qz341f Qz3420 Qz33ac Qz16ff Qz3143 Qz1d Qze5 Qz9ec Qzd57 Qz50 Qz12c7.
Import SourceSemantics.

Import Qz3426 Qz1ace Qz13d6 Qz1a59 Qz2e3 Qz13ce Qz3388 Qz33ab Qz31a5 Qz31a0 Qz30c7 Qz319a Qz31c3 Qz31c2 Qz2e83 Qz1cb6 Qz2f5 Qz2ea6 Qz313d Qz30c3 Qz30e7 Qz21c2 Qz3040 Qz1b0a Qz1b90 Qz1b19 Qz2061 Qz13a3 Qz3260 Qz30c0 Qz3020.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition ordinary_storage_entry (start head pre:S) bs pl rows n bo arr tx log buf dir msg fence first
(owns:word 64->N->Prop) (Live:S->Prop):=
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre /\
storage_chains bs pl rows n bo arr tx log buf msg fence first pre /\
receipt_root_query head msg owns /\
exists sel,covered_reads dir (w2n arr+128) (w2n tx) sel pre /\
cache_clear_of sel pre /\forall p len,sel p len ->owns p len.

Theorem ordinary_storage_dispatch input ctxt s0 k lower (head pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
state_frame a=state_frame pre ->driver_stack_placed a ->
((w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)launch_bytes) ->
(List.In(w2n op)launch_bytes ->runtime_tables_owning b bs tx msg fence first owns ->caller_table_links b ->
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first) ->
(w2n op=85 ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->store_memory lower a ev rec) ->
(w2n op=255 ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->destruct_fields a ev rec) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->
G a ->G b.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Gap Base Room Prefix On Cut Eq Stack Kind Launch Writes Fields Fetch E Time G
(Heads & Storage & Query & sel & ReadSel & Clear & Pick) Live.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre (eq_sym Eq) Live)as Pre.
pose proof Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & Order0) & (Targets & _) & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables & Sponge & Bl & End & Warm & Core & Caller & Jname & Jcap).
pose proof Warm as(e & r & aa & ak & _ & _ & _ & Links).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1(proj1 Pre))as Rt.
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Fresh].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(executing_stack_floor pre ev rec X)as Small.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Order:storage_key_order bs tx).
{ pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & _).
split;[apply block_key_above_record|];lia. }
assert(Handler:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower).
{ intros wide Incl.
destruct Kind as[Byte|Start].
2:{ assert(Cases:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/ (w2n op=244 \/w2n op=250)).
{ unfold launch_bytes in Start;cbn[List.In]in Start;intuition congruence. }
destruct Cases as[Paid|[Paid|Quiet]].
{ pose proof(registered_creation_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create")=function_body(opcode_decl 240))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create2")=function_body(opcode_decl 245))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(registered_paid_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_call")=function_body(opcode_decl 241))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_callcode")=function_body(opcode_decl 242))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(registered_quiet_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Quiet as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_delegatecall")=function_body(opcode_decl 244))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_staticcall")=function_body(opcode_decl 250))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
}
destruct Byte as[IsSload|[IsStore|IsDestruct]].
- assert(Fetch84:eval a frame_opcode_fetch=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
unfold payment_handler;rewrite IsSload;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sload")=function_body guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_load_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D Site Fetch84 E Xa Fr Space (proj2 Links) U P Time BufA Old
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Gap Bounds Room (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
call z res At eq_refl Run Good Reg)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )].
- assert(Fetch85:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
unfold payment_handler;rewrite IsStore;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sstore")=function_body guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_store_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
((ev,rec)::tail) ws dir floor packet stop wide sel D Site Fetch85 E Xa Fr Space (proj2 Links) U P
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(Fetch255:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
unfold payment_handler;rewrite IsDestruct;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_selfdestruct")=function_body guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_destruct_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch255 E Xa Fr Space (proj2 Links) U P
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)packet_writers).
{ destruct Kind as[[->|[->| ->]]|Start];try(cbn;tauto).
destruct Start as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbn;tauto. }
assert(Transfer:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
runtime_tables_owning a bs tx msg fence first wide ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\caller_table_links b).
{ intros wide Incl T0.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower Ma Writer (Handler wide Incl))as Leaf.
exact(proj1(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a b op lower
Fetch Ma (Incl _ _ (Base _ _ (or_intror(conj eq_refl eq_refl)))) Room Leaf E Time
(conj(conj(conj T0(proj2(proj1 Live))) Caller) Stack))). }
assert(Move:preserves_regions a b bs tx msg fence first).
{ intros Q T0;pose proof(join_reservations a bs tx msg fence first owns Q (proj1(proj1 Live)) T0)as Both.
eexists;split;[exact(proj1(proj1(Transfer _ (fun _ _ H=>or_introl H) Both)))|intros;now right]. }
destruct(Transfer owns (fun _ _ H=>H)(proj1(proj1 Live)))as(Reg & Linked).
split;[exact Reg|].
destruct Kind as[Byte|Start].
2:{ exact(ordinary_pin_return start a b bs pl rows n bo arr tx log buf msg fence first packet
(Launch Start (proj1 Reg) Linked) Move (proj1(proj2 Live))(proj2(proj2 Live))). }
assert(Post:storage_head bs pl rows n bo arr tx log buf msg fence first b ((ev,rec)::tail) /\cache_motion a b).
{ destruct Byte as[IsRead|[Store|Destruct]].
- assert(ActiveAt:forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->
steady_live start head bs pl rows n bo arr tx log buf msg fence first G x ->
forall z,state_frame z=state_frame x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z).
{ intros x Past _ _ ((Lx & (_ & _ & _ & J) & _) & _) z F.
destruct(J Past Lx z F)as(_ & _ & _ & _ & Act & _);exact Act. }
pose proof(packet_load_step input ctxt s0 k head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(steady_live start head bs pl rows n bo arr tx log buf msg fence first G) D U P ActiveAt
(steady_load start head bs pl rows n bo arr tx log buf msg fence first G lower))as Step.
destruct(Step pre Prefix On ltac:(lia) (conj(conj Pre(conj Heads Storage))(conj Keys Targets)) a b op Eq Site Fetch E Time Move
ltac:(rewrite IsRead;cbn;intuition discriminate) root stack ev rec tail l Nest Chain AllRes Xa Buf IsRead)as(_ & Obs & Keep).
unfold w2w in Fetch;rewrite IsRead in Fetch.
exact(load_storage_head input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Fetch E Move Nest Xa Res Old
(stationary_back a b root stack ev rec tail l Nest Xa Obs Keep)).
- specialize(Writes Store ev rec Entry Fr Space).
unfold w2w in Fetch;rewrite Store in Fetch.
destruct(store_storage_packets input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Core Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old)as(_ & Obs & Keep).
exact(store_storage_head input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old
(stationary_back a b root stack ev rec tail l Nest Xa Obs Keep)).
- unfold w2w in Fetch;rewrite Destruct in Fetch.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
pose proof T as(hp & _ & _ & _ & Ptr & _).
destruct(destruct_storage_head input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E Time Layout (proj2(proj2(proj2 Links))) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Jname (Fields Destruct ev rec Entry Fr Space) Bl End Ca Nest Xa Ptr BufA Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(receipt_order_frame pre a Eq Order0)(packet_stack_frame pre a msg Eq Pack)
(packet_owner_frame pre a bs tx msg fence first Eq Owned) Move Old)as(_ & Post & Motion).
exact(conj Post Motion). }
pose proof Bounds as(_ & LB & BA & AT & _).
change(2701132496<=w2n bs)in Sponge.
exact(ordinary_cache_motion start a b bs pl rows n bo arr tx log buf msg fence first packet ((ev,rec)::tail)
ltac:(lia) ltac:(lia) AT Room (run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,a)(proj1 Ma)eq_refl _ _ E)
(proj2(proj2 Live)) Move (proj2 Post)(proj1 Post)).
Qed.
End Qz3427.

Module Qz3428.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f40 Qz2692 Qz25eb Qz184f Qz46 Qz19b1 Qz12f9 Qz50 Qzefa Qz1553 Qz5 Qz67b Qz9fd Qz1654 Qz19ae Qz162 Qz1444 Qzc31.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cba Qz1eef Qz1cc4 Qz32a3 Qzd6c Qzf0b.

Import Qz20dc Qz2f5 Qz2a5 Qz1 Qz3a4 ProtectedGlobal Qz155a Qz17 Qzdb Qz11fa Qz436.
Import pan_commonProps.


Import Qz3380 Qz155e Qz155f.
Import list.


Import Qz3381 Qz3384 Qzdea Qz7e Qz50 Qz2ff.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1589 Qzf3c Qzf3d Qzf3b Qzf3e Qze01 Qz38f Qzd8a Qz60f Qze5 Qz2a5 ProtectedGlobal Qz2f5 Qz659 Qz1 Qz2a0 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3385 Qz158b Qz2da4.
Import Qzd62 Qz3 Qz18f8 Qz1735 Qz17bb Qz191e Qz45b Qz17 Qz2ff Qz945 Qz31f Qz7e Qz323a Qz30fa Qz1a7e Qz18a4 Qz5 Qz67b Qz162 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import Qz1a7d Qz1924 Qz1a59 Qz191d Qz40a Qz1a6b Qz1eda Qz3380.

Local Example restore_ws:
call_global_check (strlit "ws")(preserves_key (strlit "ws") 9)(function_body guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

(* Only journal targets outside the fixed transaction rows need an
   additional separation proof, and only for arrays above the record. *)
Definition cache_journal_clear (s:S) (bs arr tx log:word 64) :=
forall world item,live_cache s world item ->cache_placed s world bs ->
forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->w2n tx<w2n b+len ->
journal_separated s tx log b len.

Theorem restore_process_cache (start s t:S) bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->cache_journal_clear s bs arr tx log ->
evaluate(function_body guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run
(world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place & Cache & Gap & Apart & Tables).
pose proof(full_globals_sound (strlit "ws") _ (preserves_key_sound (strlit "ws") 9) _ restore_ws s t _ (proj1 M) Run)as Ws.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(restore_exit s t _ Run)as(last & W & _ & ->).
destruct(payment_restore_iterations s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & (_ & _ & _ & Grow) & Reserve & Pass).
pose proof(Reserve owns Tables)as New.
pose proof New as(top & _ & _ & _ & Ht & At & Ct & _).
pose proof Cache as(hp & Ptr & A & Cap & Low & Ready).
pose proof Tables as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(warm_heap_unique s h hp H Ptr)as Eq;subst h.
destruct(Grow (w2n hp)(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Cap))))as(h1 & P1 & Le & _).
pose proof(warm_heap_unique last h1 top P1 Ht)as E1;subst h1.
assert(Below:forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
contained_word b len a ->memory last a=memory s a).
{ intros b len a L Size Before C.
refine(proj2(Pass b len (fun _=>False)L Size _
(Qz30fa.journal_before_transaction s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior b len Live Floor Links Before))a C).
intros ht Ph;rewrite(warm_heap_unique s ht hp Ph Ptr);lia. }
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Low88:88<=w2n world)by(unfold sourceBase in Low;lia).
apply(process_exit_frame start last (empty_locals last) bs arr tx msg fence first packet eq_refl).
exists world,item,owns,bytes.
do 5(split;[assumption|]).
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s last world bs lo hi (table_address item) Forest Eq Room).
intros a L U;apply(Below world (w2n bs-w2n world));unfold contained_word;lia.
- split;[|exact(conj Gap(conj Apart New))].
exists top;refine(conj Ht(conj At(conj Ct(conj Low _)))).
refine(cache_regions_frame s last hp top world item Ready Le Ws Dom Byte _).
intros b len a Reg Cell.
destruct(cache_regions_fit s hp world item Low Ready b len Reg)as(L & Size & Fit).
destruct(N.le_gt_cases(w2n b+len)(w2n tx))as[Early|Late].
+ exact(Below b len a L Size Early Cell).
+ destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg)as[Bad|Up];[lia|].
pose proof(proj2(Apart b len Seg Up))as O.
pose proof(tracked_from_live s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False)Live Tables O (Clear world item Cache Place b len Seg Up Late)
ltac:(intros;contradiction) ltac:(intros;contradiction))as Track.
refine(proj2(Pass b len (fun _=>False)L Size _ Track)a Cell).
intros ht Ph;rewrite(warm_heap_unique s ht hp Ph Ptr);lia.
Qed.
End Qz3428.

Module Qz3429.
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
Import Qz1cba Qz20fd Qz1a59 Qzd62 Qzdb Qz191e Qz1c6 Qz2e3 Qzd57 Qzf43 Qzf Qz191d Qz1c30 Qz50 Qz51 Qz3041 Qz2e71 Qz2e88 Qz30c3 Qz30ee Qz1b90 Qz1b0a Qzd78 Qzd6c Qz67b Qz9fd Qz162.
Import Qz2e8e.
Import Qz1f52.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

Import Qz30ef Qz3428 Qz18b3.

(* A restored row is either a fixed transaction slot or registered.
   Below the registry floor even the latter cannot reach the cache. *)
Lemma storage_replay_input (s:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf msg fence first frames:
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
cache_journal_clear s bs arr tx log /\
exists address,floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).
Proof.
intros(_ & _ & _ & address & lo & prior & Le & Live & Floor & Gap).
split.
- intros world item Cache Place b len Seg Up Late cnt i hp r E Lt T H Ready No c k Part.
destruct Live as(count & inner & Name & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist & _).
rewrite Name in E;injection E as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
+ exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
+ exfalso;apply No;exists 32;split;[cbn;auto|congruence].
+ destruct(N.le_gt_cases(w2n b+len)lo)as[Low|High].
* left;pose proof(Floor _ Reg);pose proof(reusable_table_start s hp r c k Ready Part);lia.
* apply(Gap hp r H Ready Reg b len c k);[|exact Part].
right;split;[lia|exists world,item;auto].
- exists address,prior;split;[exact Live|].
intros p R;exact(N.le_trans _ _ _ Le (Floor p R)).
Qed.
End Qz3429.

Module Qz342a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz7e Qz19d Qz50 Qz3 Qz5 Qze6 Qz8c Qz1a2 Qz38f Qz6d2 Qz2a0 Qz131 Qz1 Qz17 Qz4d Qz4c Qz46 Qz1a3 Qzd8a Qzd89 Qzdce Qz9e1 Qz9e0 Qz9df.
Open Scope N_scope.
Import Parameters.
Import Qz1d Qz199 Qzf3b Qze01 Qz260 Qz3c Qz1c1 Qz3a5 Qz390 Qze7c Qz469 Qzf3c Qzf3d Qz22 Qz60f Qz5f2 Qz2ff Qz9d6 Qz5f Qz2f7 Qz17.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf3e Qzf3a Qz455 Qz63 Qz49 Qz7f.
Import Qz9b4 Qz31f Qz12c7.
Lemma epilogue_restore_at_entry {F}(s t:state 64 F)(P:state 64 F->Prop) lower:
code s=guest_table ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall q args x body ls rt v z,reached Qz455.epilogue_call s q x ->
calls_here q(strlit "state_restore")args ->Qz7e.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame s ->P call ->P z) ->
evaluate(Qz455.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Hit:reached Qz455.epilogue_call s(function_body guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with (rt:=rt)].
exists vs;exact(conj Args(conj L(returned_discard_has_clock _ _ _ _ Run))). }
cbv[function_body guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _ (fun x y v H=>falls_through_sound p eq_refl x y _ H) Body)as(mid & Choose & End);
pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:state_frame(set_locals(locals s)z)=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _ (If ?g ?a ?b) _=>
destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;
pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(ordinary_call_exit _ _ _ _ _ Choose Logic.I)as(vs2 & p & locals2 & shape2 & value & out & Args2 & Lookup & E & _ & ->).
apply(Move out (set_locals(locals en)out) eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site (conj eq_refl eq_refl) _ E _ eq_refl (Move en (set_locals locals2(dec_clock en)) eq_refl Pen)).
+ exists vs2;exact(conj Args2(conj Lookup(returned_discard_has_clock _ _ _ _ Choose))).
+ pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as <-;exact Pen.
Qed.

Import Qz30ef Qz3429 Qz3261 Qz2b72 Qz3428 Qz191e Qz1a7e Qz189c Qz18a0 Qzd62.
Import HostMemory.

Lemma ordinary_replay_at_entry (s x:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf msg fence first frames dir:
state_frame x=state_frame s ->
caller_table_links s ->history_read_limit s dir (w2n tx) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
caller_table_links x /\history_read_limit x dir (w2n tx) /\cache_journal_clear x bs arr tx log /\
exists address,floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).
Proof.
intros Same Links Limit Head.
split;[exact(caller_table_links_frame s x Same Links)|].
split;[exact(history_limit_same s x dir (w2n tx) Same Limit)|].
apply(storage_replay_input x bs pl rows n bo arr tx log buf msg fence first frames).
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first s x frames Same Head).
Qed.
End Qz342a.

Module Qz342b.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma cache_root_finish (s t:S):
mapped s ->evaluate(root_finish,s)=(None,t) ->G s ->G t.
Proof.
intros M Run (Reg & Cold & Cache).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- apply(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Heap
(Keys (strlit "ws") eq_refl) Cold Cache).
Qed.

Theorem ordinary_cache_active (s t:S) rv:
mapped s ->G s ->(~settled_root_entry s ->~matched_empty_root s ->Done t) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->Done t.
Proof.
intros M Initial Sites Run.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Same.
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(classic(settled_root_entry s))as[Stopped|More].
{ destruct(proj2(finished_root_result s t rv k M Stopped Run Work))as[E|(ep & fin & E & Root & Back)].
- exact(proj2(proj2(Same s t E Initial))).
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
exact(proj2(proj2(Same fin t Back(cache_root_finish ep fin Me Root (Same s ep E Initial))))). }
destruct(classic(matched_empty_root s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(proj2(proj2(matched_empty_root_driver s t rv k G M Ready Run Work Same _ _ Initial)))).
- intros x y Mx Root;exact(cache_root_finish x y Mx Root).
- intros en last err v Eq Arg Body (Re & Cold & Cache).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact M).
assert(A:active_child en ev)by(change(active_child(state_frame en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eq:globals en=globals s);exact Cur).
destruct(exception_catalog_footprint en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+ refine(registered_table_heap_frame en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(packet_cache_open start en last hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (exception_fn,en) (proj1 Me) eq_refl _ _ Body) Cold Cache).
Qed.
End Driver.
End Qz342b.

Module Qz342c.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz7e Qz1d.

Open Scope N_scope.

(* A timeout in any dynamically reached subprogram must also time out the
   enclosing program.  This is the backwards half of [child_exit_clock]. *)
Lemma child_timeout_propagates {F} p (s : state 64 F) q (u : state 64 F) t :
child_run p s q u ->
evaluate (q,u) = (Some panSem.TimeOut,t) ->
fst (evaluate (p,s)) = Some panSem.TimeOut.
Proof.
intros Edge; destruct Edge; intro Timeout.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H, H0.
change (evaluate (p,set_locals (locals s |+ (x,val)) s) =
(Some panSem.TimeOut,t)) in Timeout.
rewrite (proj2 (bool_decide_spec _) eq_refl). rewrite Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H.
assert (Fix : fix_clock s (None,u) = (None,u)) by (rewrite <- H; apply fix_clock_evaluate).
rewrite Fix, Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H.
cbn [ValWord] in *.
change (evaluate (if negb (bool_decide (w = n2w 0)) then p else q,s) =
(Some panSem.TimeOut,t)) in Timeout.
destruct (negb (bool_decide (w = n2w 0))); rewrite Timeout; reflexivity.
- destruct H as (vs & Args & Lookup & Nonzero).
rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite Args, Lookup.
rewrite (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
rewrite Timeout. reflexivity.
- destruct H as (vs & Args & Lookup & Nonzero).
rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite Args, Lookup.
rewrite (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H.
cbn [ValWord].
destruct (negb (bool_decide (w = n2w 0))) eqn:Nonzero; [|apply negb_false_iff in Nonzero; apply bool_decide_spec in Nonzero; contradiction].
rewrite (proj2 (N.eqb_neq _ _) H1), fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H.
cbn [ValWord].
destruct (negb (bool_decide (w = n2w 0))) eqn:Nonzero; [|apply negb_false_iff in Nonzero; apply bool_decide_spec in Nonzero; contradiction].
rewrite (proj2 (N.eqb_neq _ _) H1), H2.
assert (Fix : fix_clock (dec_clock s) (r,u) = (r,u)) by (rewrite <- H2; apply fix_clock_evaluate).
rewrite Fix. destruct H3 as [E|E]; rewrite E; rewrite Timeout; reflexivity.
- destruct H as (vs & Args & Lookup & Nonzero).
rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite Args, Lookup.
rewrite (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
rewrite H0. rewrite H1, H2.
destruct (is_valid_value s Local key exn) eqn:Valid; [|discriminate].
rewrite (proj2 (bool_decide_spec _) eq_refl), (proj2 (bool_decide_spec _) eq_refl), Timeout. reflexivity.
- destruct H as (vs & Args & Lookup & Nonzero).
rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite Args, Lookup.
rewrite (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
rewrite H0. rewrite (proj2 (bool_decide_spec _) H1), (proj2 (bool_decide_spec _) H2).
rewrite Timeout. reflexivity.
Qed.

Theorem reached_timeout_propagates {F} root (start : state 64 F) p (s : state 64 F) :
reached root start p s ->
forall t, evaluate (p,s) = (Some panSem.TimeOut,t) ->
fst (evaluate (root,start)) = Some panSem.TimeOut.
Proof.
intros Path; induction Path; intros t Timeout; [exact (f_equal fst Timeout)|].
pose proof (@child_timeout_propagates F p s q u t H Timeout) as ParentTimeout.
destruct (evaluate (p,s)) as [r z] eqn:Parent; cbn in ParentTimeout.
subst r. eapply IHPath. reflexivity.
Qed.

Lemma source_outcome_result_not_timeout r out :
source_outcome r out -> r <> Some panSem.TimeOut.
Proof.
unfold source_outcome. destruct r as [[| | | | value | tag value | event] |];
simpl; intros Outcome Timeout; try contradiction; discriminate Timeout.
Qed.
End Qz342c.

Module Qz342d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b6 Qz2068 Qz21ae Qz3 Qz1 Qz1c1 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f55 Qz44e Qz13ce Qz1197 Qz2ce Qz2e8e Qz93e Qz454 Qz455 Qz1c1 Qz51 Qz2846.


Import Qz9d3 Qz342c.

Import Qz26b5 Qz1c29 Qz457 Qz1bf Qz1c2 Qz7f Qz250 Qz3414 Qzf43 Qz25f.
Lemma returning_dispatch_edge {F}(head x b last:state 64 F) pc rv lower (Live:state 64 F->Prop):
let a:=frame_call_state(before_selection(dec_clock x))pc in
let z:=leave_dispatch(dec_clock x)b pc in
evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Qzf43.driver_prefix head x ->live_history Live head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,z) ->
evaluate(frame_dispatch_call,a)=(None,b) ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
(forall j,~cleanup_step(dec_clock x)z j) ->
history_dispatch_edge Live head a b lower.
Proof.
intros a z Driver Limit Past History On Step Call Pc NC.
assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,leave_dispatch.
do 3(rewrite leave_go by discriminate).
rewrite(framed_h_sound (strlit "go") frame_dispatch_call eq_refl _ _ _ Call Logic.I).
unfold a;cbn[frame_call_state before_selection set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z frame_guard=eval x frame_guard)by(unfold frame_guard;cbn[eval];now rewrite G).

destruct(frame_loop_enter _ On)as(w & Test & NZ & Cl).
assert(Path:reached driver head frame_loop z).
{ eapply reached_child;[exact(buffer_prefix_reached head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step (or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(frame_loop,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold frame_loop;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(reached_timeout_propagates _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(inner_exit_after_outer _ _ _ _ Next)as Bound.
destruct(evaluate(frame_iteration,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
assert(Again:enters_loop frame_guard z=true).
{ unfold enters_loop;rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite (proj2(N.eqb_neq _ _)Pos);reflexivity. }
assert(High:lower<clock z)by lia.
exists x,pc;exact(conj Past(conj History(conj On(conj Step(conj Again(conj High(conj eq_refl(conj Pc NC)))))))).
Qed.

Lemma returning_dispatch_time {F}(Live:state 64 F->Prop) head a b lower:
history_dispatch_edge Live head a b lower ->lower+1<=clock b.
Proof.
intros(x & pc & _ & _ & _ & _ & _ & High & _);change(lower<clock b)in High;lia.
Qed.
End Qz342d.

Module Qz342e.
Import Qz342d Qz3141 Qz3414.
Import Qz1 Qz5.
Import Qz1bf Qz1c5 Qz7e Qz2ff.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_sites (s:S) :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(has_word b(strlit "go")(n2w 0) /\Done b) \/G b) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~(priced_stack_at a op /\driver_stack_placed a) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
history_dispatch_edge G s a b lower ->payment_origin G s a lower ->G a ->G b).

Theorem ordinary_cache_return(s t:S)rv:
mapped s ->G s ->(~settled_root_entry s ->~matched_empty_root s ->ordinary_cache_sites s) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Done t.
Proof.
intros M Init Sites Run Time.
refine(ordinary_cache_active start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv M Init _ Run).
intros More Other0;destruct(Sites More Other0)as(Finish & Other).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
pose proof(process_exit_frame start)as FrameAny.
assert(Gf:forall x y,state_frame y=state_frame x ->Done x ->Done y)
by(intros x y E;exact(FrameAny x y bs arr tx msg fence first packet E)).
apply(history_continuing_invariant G (fun x=>Done x) s t rv lower Lf Gf Init (proj2(proj2 Init)));[|exact Run|exact Time].
intros x y j (pre & Prefix & History & On0 & ->) At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(frame_loop_enter _ On0)as(w & _ & _ & Pos);lia. }
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done0 & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
- assert(Origin:payment_origin G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).
destruct(Finish _ _ Site Done0 End Cut Origin (Lf _ _ Frame Before))as[(Stop & Z)|Next].
+ split;[eapply(Gf fin);[reflexivity|exact Z]|].
intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ split;[eapply(Gf fin);[reflexivity|exact(proj2(proj2 Next))]|].
intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
pose proof(returning_dispatch_edge s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(priced_stack_at a op /\driver_stack_placed a))as[(Test & ev & rec & Fr & Low & Gap & St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(registered_table_heap_frame a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 Ma) eq_refl _ _ Body) Cold Cache). }
split;[eapply(Gf out);[reflexivity|exact(proj2(proj2 Next))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End Qz342e.

Module Qz342f.
Import Qz1e5b.
Import Qz2ea7 Qz21b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f40 Qz2692 Qz25eb Qz184f Qz46 Qz19b1 Qz12f9 Qz50 Qzefa Qz1553 Qz5 Qz67b Qz9fd Qz1654 Qz19ae Qz162 Qz1444 Qzc31.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cba Qz1eef Qz1cc4 Qz32a3 Qzd6c Qzf0b.

Import Qz20dc Qz2f5 Qz2a5 Qz1 Qz3a4 ProtectedGlobal Qz155a Qz17 Qzdb Qz11fa Qz436.
Import pan_commonProps.


Import Qz3380 Qz155e Qz155f.
Import list.


Import Qz3381 Qz3384 Qzdea Qz7e Qz50 Qz2ff.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1589 Qzf3c Qzf3d Qzf3b Qzf3e Qze01 Qz38f Qzd8a Qz60f Qze5 Qz2a5 ProtectedGlobal Qz2f5 Qz659 Qz1 Qz2a0 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3385 Qz158b Qz2da4.
Import Qzd62 Qz3 Qz18f8 Qz1735 Qz17bb Qz191e Qz45b Qz17 Qz2ff Qz945 Qz31f Qz7e Qz323a Qz30fa Qz1a7e Qz18a4 Qz5 Qz67b Qz162 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import Qz1a7d Qz1924 Qz1a59 Qz191d Qz40a Qz1a6b Qz1eda Qz3380.

Import Qz3428 Qz25ce Qz33a8 Qz329b Qz1cb6.
Theorem restore_ordinary_cache_clear (start s t:S) bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->cache_journal_clear s bs arr tx log ->
evaluate(function_body guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
cache_journal_clear t bs arr tx log /\
(forall w q,live_cache s w q ->live_cache t w q) /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit (world & item & Gaps & Place & Cache & Sep & Tables).
pose proof(restore_process_cache start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit)as New.
enough(Both:cache_journal_clear t bs arr tx log /\ (forall w q,live_cache s w q ->live_cache t w q) /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first).
{ destruct Both as(C & W & Created);exact(conj C(conj W(conj Created New))). }
destruct New as(w & next & owns & bytes & _ & _ & _ & _ & _ & Loc & Curr & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_state_restore,s)
(proj1 M) eq_refl _ _ Run)as Ws.
pose proof Cache as(hp & Ptr & A & Cap & Low & Ready).
pose proof Curr as(_top & _ & _ & _ & _ & Key & _).
pose proof Ready as(Key0 & (_ & Slot) & _ & Room & _).
assert(EqW:world=w)by(assert(EqWs:FLOOKUP(globals t)(strlit "ws")=Some(ValWord world))by(exact(eq_trans Ws Key0));rewrite Key in EqWs;now injection EqWs). subst world.
destruct(restore_exit s t _ Run)as(last & W & _ & ->).
destruct(payment_restore_iterations s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & _ & Reserve & Pass).
assert(Same:item=next).
{ apply(descriptor_same s (empty_locals last) w item next Cache Curr).
destruct Place as(lo & hi & Min & tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Below:w2n bs<=w2n tx)by(unfold creation_journal_bounds in Bounds;lia).
assert(Bound:w2n tx<=w2n hp).
{ destruct Tables as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
rewrite(warm_heap_unique s hp h Ptr H);lia. }
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
gas_cell (empty_locals last) b i=gas_cell s b i).
{ intros b i L U;unfold gas_cell.
refine(proj2(Pass w (w2n bs-w2n w) (fun _=>False) _ _ _
(Qz30fa.journal_before_transaction s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf)
msg fence first prior w (w2n bs-w2n w) Live Floor Links ltac:(lia))) (b+n2w i)%w _).
- unfold sourceBase in Low;lia.
- lia.
- intros ht Ph;rewrite(warm_heap_unique s ht hp Ph Ptr);lia.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i & I & Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst next.
split.
{ intros other row C _ b len Seg Up Late.
destruct(live_cache_unique _ w item other row Curr C)as(-> & ->).
intros count i h row0 J I Slot0 Hp Ready0 Ne.
exact(replay_separation_end s last bs pl rows n bo arr tx log buf address msg fence first _ b len
(rollback_live_p_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live)
Tables (or_intror(or_intror Seg)) (Clear w item Cache Place b len Seg Up Late) Pass count i h row0 J I Slot0 Hp
(reusable_ready_frame (empty_locals last) last h row0 eq_refl Ready0) Ne). }
split.
{ intros other row C;destruct(live_cache_unique s w item other row Cache C)as[-> ->];exact Curr. }
apply(creation_cache_frame last (empty_locals last) bs pl rows n bo arr tx log buf msg fence first eq_refl).
exists w,item;exact(conj Gaps(conj Loc(conj Curr(conj Sep(Reserve _ Tables))))).
Qed.

Theorem restore_ordinary_cache (start s t:S) bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->cache_journal_clear s bs arr tx log ->
evaluate(function_body guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit Cold.
exact(proj2(proj2(restore_ordinary_cache_clear start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit Cold))).
Qed.
End Qz342f.

Module Qz3430.
Import Qz342d Qz3141 Qz3414.
Import Qz342a Qz30ef.
Import Qz31f.
Import Qz1 Qz5.
Import Qz1bf Qz1c5 Qz7e Qz2ff.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.
Import Qz455 Qz1a83 Qz1972 Qz44c Qz454 Qz456 Qz342e Qz4d0 Qz2d9a.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_branches (s:S) :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(forall q args x body ls rt v z,reached Qz455.epilogue_call a q x ->
calls_here q(strlit "state_restore")args ->Qz7e.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame a ->G call ->G z) /\
(forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->G b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~(priced_stack_at a op /\driver_stack_placed a) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
history_dispatch_edge G s a b lower ->payment_origin G s a lower ->G a ->G b).

Lemma ordinary_cache_split (s:S):
mapped s ->ordinary_cache_branches s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M (Branches & Other);split;[|exact Other].
intros a b At D E Cut Origin Ga.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Branches a b At D E Cut Origin Ga)as(Restore & Child).
destruct(finish_branches_root a b D E)as(ep & _ & Epi & Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_ & Run)|(_ & _ & Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
pose proof(epilogue_restore_at_entry a ep G lower (proj1 Ma)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)
Restore Epi Time Ga)as Ge.
destruct Exit as[(_ & Run)|(Kind & Path & Arm)].
- left;split;[exact(root_finish_clears_go ep b Run)|].
exact(proj2(proj2(cache_root_finish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b (mapped_preserved _ _ _ _ Epi Ma) Run Ge))).
- right;exact(Child ep Epi Kind Path Arm Ge).
Qed.
End Driver.
End Qz3430.

Module Qz3431.
Import Qz342a Qz30ef.
Import Qz31f.
Import Qz1 Qz5.
Import Qz1bf Qz1c5 Qz7e Qz2ff.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.
Import Qz455 Qz1a83 Qz1972 Qz44c Qz454 Qz456 Qz342e Qz4d0 Qz2d9a.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz18f8 Qzd68 Qz1735 Qz17bb Qz191e Qz17 Qz2ff Qz945 Qz31f Qz7e Qz2b72 Qz30fb Qz30f8 Qz30f9 Qz30e0 Qz1a7e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.
Import Qz342f Qz3428 Qz3430 Qz323a.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition replay_data (call:S):=
caller_table_links call /\history_read_limit call dir (w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,floored_live call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).

Theorem ordinary_replay_call (call z:S) v:
mapped call ->
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(function_body guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
G call ->
(FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data call) ->
G z.
Proof.
intros Ms Base Bounds Ev Gc Replay.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z v Eq Ev)as ->.
exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call (empty_locals call) eq_refl Gc).
- pose proof(Replay Ne)as Direct.
destruct Direct as(Links & Limit & Clear & address & Live).
destruct Gc as(R & Cold & Cache).
split.
+ pose proof(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call z address Ms Links Bounds Live (proj2 R) Limit)as Separate0.
destruct(restore_exit call z _ Ev)as(last & W & _ & ->).
destruct(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call (empty_locals last) (fun b len K=>Base b len(or_introl K)) Separate0 call last eq_refl eq_refl W)
as(addr & prior & Seed & Steps).
apply(registered_message_frame last (empty_locals last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(history_journal_packets bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+ destruct Live as(prior & Live & Floor).
exact(restore_ordinary_cache start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Ms Links Bounds Live Floor Clear Ev Cache Cold).
Qed.
End Driver.
End Qz3431.

Module Qz3432.
Import Qz189c.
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
Import Qz2464 Qz1a7d Qzdb Qz18f8 Qz1733 Qz46 Qze5 Qzd78 Qz1a51 Qz5 Qz9fd Qz162.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).


Import Qz1d6f Qz323d Qz3431 Qz1a74 Qz3428 Qz329b Qz1cba Qz21b1 Qz1a7e Qz191e Qzd62 Qz18a0 Qz17 Qz31f Qzd6c Qzde9.

Lemma replay_operand (x y:T) bs pl rows n bo arr tx log buf dir msg fence first floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->
caller_table_links x ->creation_cache x bs pl rows n bo arr tx log buf msg fence first ->
cache_journal_clear x bs arr tx log ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first x ->
operand_heap x y ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first y.
Proof.
intros M Bounds Links (world & item & _ & Place & Cache & _ & Tables) Clear Start Op.
destruct(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first x y floor M Bounds Start Op)as(Limit & End).
destruct Op as(G & D & B & W).
destruct Bounds as(Before & After & Bo & Arr & _).
destruct Start as(_ & address & prior & Prev & Fit).
pose proof(rollback_live_p_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Prev)as Live.
pose proof Live as(rn & _ & _ & N & Cap & _ & _ & (h & _ & _ & _ & H & Al & Max & _ & TL & MF & Fst & Limit0 & _) & _).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply W;change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(payment_runtime_frame x y bs tx msg fence first _ h h Tables _ Links).
constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- refine(conj Limit(conj _ End)).
assert(New:live_cache y world item).
{ destruct Cache as(top & P & A & Top & Low & C).
exists top;refine(conj _ (conj A(conj Top(conj Low _)))).
- unfold heap_ptr_at;now rewrite G.
- refine(cache_regions_frame x y top top world item C (N.le_refl _) _ D B _);[now rewrite G|].
intros b len a R (_ & Hi);apply W.
pose proof(proj2(proj2(cache_regions_fit x top world item Low C b len R))).
change(w2n top<=scratchStart)in Top;lia. }
intros w row Cy _ b len Seg Up Late.
destruct(live_cache_unique y world item w row New Cy)as(-> & ->).
pose proof(Clear world item Cache Place b len Seg Up Late)as Sep.
intros count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as <-.
unfold heap_ptr_at in Hp;rewrite G,H in Hp;injection Hp as <-.
rewrite(journal_cell_keep x y log tx h i 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame y x h h _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl (eq_sym D)(eq_sym B)).
intros c k a Region(Lo & Hi);symmetry;apply Keep;pose proof(ready_segments_below y h r c k Ready Region);lia.
+ intros(off & Io & S);apply NotTx;exists off;split;[exact Io|].
unfold gas_cell in S|-*;rewrite Keep;[exact S|].
rewrite frame_slot_offset by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End Qz3432.

Module Qz3433.
Import Qzdb.
Import Qz342a Qz30ef.
Import Qz31f.
Import Qz1 Qz5.
Import Qz1bf Qz1c5 Qz7e Qz2ff.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.
Import Qz455 Qz1a83 Qz1972 Qz44c Qz454 Qz456 Qz342e Qz4d0 Qz2d9a.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz18f8 Qzd68 Qz1735 Qz17bb Qz191e Qz17 Qz2ff Qz945 Qz31f Qz7e Qz2b72 Qz30fb Qz30f8 Qz30f9 Qz30e0 Qz1a7e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.
Import Qz342f Qz3428 Qz3430 Qz323a.

Import Qz1e5b Qz1f40 Qz2b72 Qz162 Qz329b Qz1cba Qz1a7d Qz3261 Qz3429 Qz33a8 Qz3385 Qz323d Qz18a0.
Import ListNotations.
Lemma cache_clear_same (x y:S) bs arr tx log:
state_frame y=state_frame x ->cache_journal_clear x bs arr tx log ->cache_journal_clear y bs arr tx log.
Proof.
intros E Old w row Live Place b len Seg Up Late count i hp r J I Slot Hp Ready NotTx.
assert(X:cache_placed x w bs).
{ change(cache_placed(state_frame x)w bs);rewrite <-E;exact Place. }
pose proof(live_cache_same y x w row Live (f_equal (fun s=>(memory s,globals s)) (eq_sym E))
(f_equal (@memaddrs 64 _) (eq_sym E))(f_equal (@be 64 _) (eq_sym E)))as C.
assert(G:globals y=globals x)by exact(f_equal (@globals 64 _) E).
assert(M:memory y=memory x)by exact(f_equal (@memory 64 _) E).
unfold gas_cell in Slot,NotTx;unfold heap_ptr_at in Hp;rewrite G in J,Hp;rewrite M in Slot,NotTx.
exact(Old w row C X b len Seg Up Late count i hp r J I Slot Hp
(reusable_ready_frame y x hp r (eq_sym E) Ready) NotTx).
Qed.

Lemma epilogue_cache_clear (start a ep:S) bs pl rows n bo arr tx log buf dir msg fence first floor packet frames:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
history_read_limit a dir (w2n tx) ->
creation_cache a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->
cache_journal_clear ep bs arr tx log /\(forall w q,live_cache a w q ->live_cache ep w q).
Proof.
intros M Ca Bounds Head Limit Cold Exit Epi.
refine(epilogue_restore_at_entry a ep (fun x=>cache_journal_clear x bs arr tx log /\
forall w q,live_cache a w q ->live_cache x w q) 0 (proj1 M) _ _ Epi (N.le_0_l _)
(conj(proj1(storage_replay_input a bs pl rows n bo arr tx log buf msg fence first frames Head))(fun _ _ C=>C))).
{ intros x y E (C & Keep);split;[exact(cache_clear_same x y bs arr tx log E C)|].
intros w q L;exact(live_cache_same x y w q (Keep w q L) (f_equal (fun s=>(memory s,globals s)) E)
(f_equal (@memaddrs _ _) E) (f_equal (@be _ _) E)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same (Clear & Keep).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Lookup)as ->.
destruct(ordinary_replay_at_entry a call bs pl rows n bo arr tx log buf msg fence first frames dir Same Ca Limit Head)
as(Links & _ & _ & address & prior & Live & Floor).
destruct(restore_ordinary_cache_clear start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Mx Links Bounds Live Floor Clear Ev (process_exit_frame start a call bs arr tx msg fence first packet Same Exit)
(creation_cache_frame a call bs pl rows n bo arr tx log buf msg fence first Same Cold))as(C & Transfer & _).
exact(conj C(fun w row L=>Transfer w row(Keep w row L))).
Qed.
End Qz3433.

Module Qz3434.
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
Import Qz18a0 Qzd62 Qz455 Qz18f8 Qz1735 Qz191e Qz17 Qz50 Qz30fa Qz1a7e Qz30ef Qz5 Qz67b Qz162 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz30fd Qz3264 Qz30f6 Qz40a Qz13e7 Qz2a5 Qz1a6b.

Import Qz21eb Qzf0a Qz1a7f Qze5 Qz44f Qzdb Qz3265 Qz323d Qz7e ProtectedGlobal Qz1 Qz2f5 Qz13e5.
Import Qz4b Qz46.
Lemma failed_creation_covered {F}(en sn mid:state 64 F) child
bs pl rows n bo arr tx log buf dir msg fence first floor (owns:word 64->N->Prop):
mapped en ->creation_journal_bounds bs tx log bo arr floor ->
caller_table_links en ->child_message_links en child msg ->frame_record child ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first en ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->
gas_cell sn child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid child 160<>panSem.Word(n2w 0) /\
covered_reads dir (w2n arr+128) (w2n tx) owns mid /\child_message_links mid child msg.
Proof.
intros M Bounds Links Child Fr (_ & addr & prior & State & Floor) Sizes Read Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
destruct(failed_replay_path sn mid child Ms K C NZ Run)as(e & last & Fe & W & Fl).
pose proof(eq_trans Fe Eq)as Frame.
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Frame).
pose proof(caller_table_links_frame en e Frame Links)as Le.
pose proof(rollback_live_p_frame en e bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first prior Frame State)as Live.
pose proof(rollback_live_p_live e bs pl rows n bo arr tx first log(n2w 0) addr (BuilderKeyBuffer buf) msg fence first prior Live)as Old.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)
as(_ & _ & Protected & _ & Pass).
split.
{ unfold gas_cell;rewrite(f_equal (@memory _ _)Fl:memory mid=memory last).
rewrite(proj1 Protected).
- rewrite(f_equal (@memory _ _)Fe:memory e=memory sn);exact NZ.
- change(w2n heap_limit)with scratchStart;destruct Fr as(L & Top & _).
rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
split.
2:{ exact(child_message_links_frame last mid child msg (f_equal memory Fl)
(journal_message_links e last bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first child
Old Protected Pass Fr (child_message_links_frame en e child msg (f_equal memory Frame) Child))). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & Max & _ & Tx & Fence & Msg & Fit & _) & _).
refine(covered_band dir tx _ owns sn mid Ms (covered_same _ _ _ _ en sn Eq Read) _ Dom Byte _ _ _).
- intros h Ptr.
assert(He:heap_ptr_at e h)by(change(heap_ptr_at(state_frame e)h);now rewrite Fe).
unfold heap_ptr_at in He,H;rewrite H in He;injection He as <-.
destruct(proj2(proj2(proj2 Protected)) (w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Max))))as(top & Stop & G & _).
exists top;split;[change(heap_ptr_at(state_frame mid)top);now rewrite Fl|exact G].
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
- intros b len O _ End p Cell;destruct(Sizes b len O)as(L & Size).
assert(Below:forall q,heap_ptr_at e q ->w2n b+len<=w2n q).
{ intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first prior b len
Live Floor Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl)
(eq_trans(proj2(Pass b len (fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End Qz3434.

Module Qz3435.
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
Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst.


Import Qz2f5 Qz1cb6.
Theorem caught_deposit_heap {F}(en z:state 64 F) child hp err:
mapped en ->active_child en child ->frame_record child ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
table_heap_frame en z hp hp /\
FLOOKUP(globals z)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals z)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") /\
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Active Fr Ptr Al Max Run.
set(P:=fun x:state 64 F=>table_heap_frame en x hp hp /\
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts")).
assert(Init:P en).
{ split;[constructor;auto;lia|auto]. }
assert(Heap:forall x,P x ->exists p,heap_ptr_at x p /\aligned 3 p /\w2n p<=w2n heap_limit).
{ intros x (Frame & _);destruct Frame;exists hp;auto. }
assert(Transfer:forall x y p,mapped x ->table_heap_frame x y p p ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y).
{ intros x y p Mx [X Y Ay By B T D E Keep] A I ([U V _ _ B0 T0 D0 E0 Prior] & A0 & I0).
assert(Eq:p=hp)by(unfold heap_ptr_at in X,V;rewrite X in V;now injection V).
subst p;split;[|exact(conj(eq_trans A A0)(eq_trans I I0))].
constructor;try assumption;try congruence.
intros a End;rewrite Keep,Prior by assumption;reflexivity. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq D E Px.
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as Gl.
pose proof Px as([_ Top _ _ _ _ _ _ _] & _).
apply(Transfer x y hp Mx);[constructor;[exact Top|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact E|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Px]. }
destruct(caught_deposit_prefix P child Fr Move Heap Transfer en z err M (conj Init Active) Run)as(Frame & A & I).
exact(conj Frame(conj A(conj I(run_keeps_key _ _ (proj1 ws_pointer_after_init)
(function_body guestFn_create_finish,en)(proj1 M)eq_refl _ _ Run)))).
Qed.
End Qz3435.

Module Qz3436.
Import Qz162 Qz3385 Qz1957 Qz46 Qz436.
Import Qz4b Qze5 Qzc Qz10.
Import Qzefc Qzf0a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz454 Qz12c7 Qz195b Qz17b9 Qz34d Qz1c5 Qz2b2 Qze5 Qzd8a Qz2f0 Qz45b Qz45f Qz17 Qzee1 Qzed4 Qz2ff Qz1911 Qz31f Qz7e Qz9ff Qz461 Qz50 Qz51 Qz30db Qz2e8f Qz18a4 Qz1a3 Qz5 Qz1958 Qz123d Qz2b7 Qz189c.
Import Qz195e Qz1233 Qz100d Qz1c2b Qz1ea0 Qz288c.
Import Qz2e8b Qz2e8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz30dd Qz2e8a Qz1b3f Qz1d.
Import Qz3 Qz1 Qz1709 Qz202b Qz30de Qz2020 Qz30df Qz1960 Qz945 Qz1964.
Import extra.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Import Qz2f5 Qzde9 Qz1957.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.
Import Qz455 Qz1a83 Qz1972 Qz44c Qz454 Qz456 Qz342e Qz4d0 Qz2d9a.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Lemma ordinary_keep (x y:S) hp:
mapped x ->heap_ptr_at x hp ->memaddrs y=memaddrs x ->be y=be x ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
scratch_frame x y ->step x y.
Proof.
intros M H Dom Byte Ws (Keys & Words) (Re & Cold & Cache).
pose proof(proj1 Re)as(top & os & fs & warm & Ptr & Al & Max & _).
assert(Eq:hp=top)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia]. }
split.
- refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Re Owned Room Frame _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame Ws Cold Cache).
Qed.

Lemma ordinary_scratch_step (p:prog 64)(x y en:S) o:
mapped en ->reached Qz34d.finish_body en p x ->
scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M At Frame E R.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & _).
refine(ordinary_keep x y hp Mx Ptr Dom Byte _ Frame R).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (p,x) (proj1 Mx)
(proj1(reached_keeps_key _ _ (proj1 ws_pointer_after_init) Qz34d.finish_body en p x (proj1 M) eq_refl At)) _ _ E).
Qed.

Definition ordinary_finish_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz34d.finish_body en site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
match classify_finish f with
|finish_other=>step call z
|finish_stack|finish_copy=>G call ->finish_layout x f args
|_=>True end.

Theorem ordinary_finish_effects(en z:S) r:
mapped en ->empty_word en ->
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) ->
ordinary_finish_writers en ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
Proof.
intros M EmptyAtEntry (kid & rec & parent & Active & Cur & Par & Fk & Fp) Calls Run Flow Cut Init.
set(P:=fun x:S=>exists y,mapped y /\G y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
apply(ordinary_keep y x h My Ptr D B);[now rewrite Gl|split;intros;[now rewrite Gl|now rewrite Mem]|exact(conj Ry W)]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qz34d.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qz1233.preserves_lexical_phrase Qz34d.finish_body en P Qz34d.finish_body).
{ refine(lexical_finish_effects Qz34d.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals HostMemory.HostMemory) E)|exact(f_equal (@memaddrs 64 HostMemory.HostMemory) E)|exact(f_equal (@be 64 HostMemory.HostMemory) E)].
- intros k e K x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
split.
2:{ destruct(finish_frame_lexical en x _ kid rec parent(proj1 M) Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ destruct(classify_finish f)eqn:Kind.
- left;unfold finish_layout;rewrite Kind;exact Logic.I.
- left;unfold finish_layout;rewrite Kind;exact(finish_frame_lexical en x site kid rec parent(proj1 M) Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(classify_exception f Kind)in Here;exact(finish_exception_unreached en x site args Lex Here).
- right;exact Site. }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(ordinary_scratch_step body (set_locals ls(dec_clock x)) y en o M Inside
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _ (lr0 _ _)(Intro en M Init) Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End Driver.
End Qz3436.

Module Qz3437.
Import Qz1a74 Qz189c.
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
Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz3435 Qz2e8a Qz3436 Qz3388 Qz338e Qz2f5 Qz1cb6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Definition ordinary_publications (entry:S):=forall x fin hp len v,
reached (function_body guestFn_create_finish) entry(function_body guestFn_set_code)x ->
payment_code_target bs tx msg fence first x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
caller_table_links x ->G x ->G fin.

Theorem ordinary_deposit (entry last:S) child r:
mapped entry ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
active_child entry child ->frame_record child ->
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets entry bs tx msg fence first child /\caller_table_links entry /\ordinary_publications entry) ->
evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Targets Run Flow Time (Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Cap & _).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as((pm & key & Ch & Ms & Cell & Above & Held) & Links & Publish).
destruct(normal_install_prefix entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(install_high entry c x child _ Fee Gl High)as(_ & Keep).
unfold gas_cell in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_ & Roof & _);rewrite(frame_slot_offset child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:payment_code_target bs tx msg fence first x).
{ destruct(payment_reserved_query entry bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1 Reg) Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
assert(Eq:memory_globals last=memory_globals y)by(rewrite <-Back;exact(f_equal (@memory_globals _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top & _ & _ & _ & Top & _).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M Hit)) Top _ _ _ _ Py).
+ rewrite D,<-(f_equal (@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qzdf8.reached_byte_order _ _ _ _ Visit);reflexivity.
+ now rewrite Globals.
+ split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_deposit_heap entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step & A & I & W).
split.
+ exact(registered_table_heap_frame entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+ exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End Qz3437.

Module Qz3438.
Import Qzc Qz10.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f40 Qz2692 Qz25eb Qz184f Qz46 Qz19b1 Qz12f9 Qz50 Qzefa Qz1553 Qz5 Qz67b Qz9fd Qz1654 Qz19ae Qz162 Qz1444 Qzc31.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cba Qz1eef Qz1cc4 Qz32a3 Qzd6c Qzf0b.

Import Qz20dc Qz2f5 Qz2a5 Qz1 Qz3a4 ProtectedGlobal Qz155a Qz17 Qzdb Qz11fa Qz436.
Import pan_commonProps.


Import Qz3380 Qz155e Qz155f.
Import list.


Import Qz3381 Qz3384 Qzdea Qz7e Qz50 Qz2ff.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1589 Qzf3c Qzf3d Qzf3b Qzf3e Qze01 Qz38f Qzd8a Qz60f Qze5 Qz2a5 ProtectedGlobal Qz2f5 Qz659 Qz1 Qz2a0 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3385 Qz158b Qz2da4.
Import Qzd62 Qz3 Qz18f8 Qz1735 Qz17bb Qz191e Qz45b Qz17 Qz2ff Qz945 Qz31f Qz7e Qz323a Qz30fa Qz1a7e Qz18a4 Qz5 Qz67b Qz162 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import Qz1a7d Qz1924 Qz1a59 Qz191d Qz40a Qz1a6b Qz1eda Qz3380.

Import Qz3428 Qz25ce Qz33a8 Qz329b Qz1cb6.
Import Qz1c2f Qzefc Qzf0a Qz21b1 Qzd6b.

Theorem ordinary_access_cache (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s h child ac sk ->child_message_links s child msg ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Ch Fr Access Links Run (world & item & Gaps & Place & Cache & Sep & Tables)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Loc & Live & Gap & Apart & Old).
destruct(live_cache_unique s world item w q Cache Live)as(<- & <-).
set(X:=cache_ownership w q bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Bs:X bs 80)by(left;left;left;left;auto).
assert(Tx:X tx 72)by(left;left;right;auto).
assert(Msg:X fence(w2n first-w2n fence))by(left;right;auto).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)s)as(k & Eff).
destruct(owned_access_rollback s t bs tx msg fence first X child h ac sk rv k
M Ch Fr Access Links Tables Bs Tx Msg Run Eff)as(_ & New & Keep & _).
set(Both:=fun b len=>X b len \/owns b len).
pose proof(join_reservations s bs tx msg fence first X owns Tables Old)as All.
pose proof(proj1(proj2(owned_access_rollback s t bs tx msg fence first Both child h ac sk rv k
M Ch Fr Access Links All (or_introl Bs)(or_introl Tx)(or_introl Msg) Run Eff)))as NewAll.
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Cache as(hp & Ptr & Al & Max & Low & Ready).
assert(Current:live_cache t w q).
{ exists hp;split;[unfold heap_ptr_at;now rewrite Keys|].
refine(conj Al(conj Max(conj Low(cache_regions_frame s t hp hp w q Ready (N.le_refl _) (Keys _) Dom Byte _)))).
intros b len a C A;exact(Keep b len a (or_intror C) A). }
assert(Placed:cache_placed t w bs).
{ destruct Place as(lo & hi & Minimum & Forest).
exists lo,hi;split;[exact Minimum|].
apply(cache_bounded_writes s t w bs lo hi hp q Forest Ready).
intros a A B Diff;exfalso;apply Diff.
apply(Keep (n2w 88)(w2n bs+80-88)a).
- left;left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split.
- exists w,q;exact(conj Gaps(conj Placed(conj Current(conj Sep New)))).
- exists w,q,Both,bytes;refine(conj (or_intror Region)(conj MsgGap(conj (or_intror Owned)
(conj End(conj Work(conj Placed(conj Current(conj Gap(conj _ NewAll))))))))).
intros b len Reg Up;destruct(Apart b len Reg Up)as(Safe & O);exact(conj Safe(or_intror O)).
Qed.
End Qz3438.

Module Qz3439.
Import Qz1 Qze5 Qzefc Qzf0a Qz4b.
Import Qz30fd Qz3267 Qzd57.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6b5 Qzdb Qz3 Qz2a5 Qz46 Qz11fa Qz17 Qz1c2f Qz10 Qzefa Qz202b Qz18a4 Qz170c Qz5 Qz67b Qz9fd Qzc Qz6b0 Qz162 Qz1175 Qzd66 Qz889 Qze55 Qze1d Qz189c.
Open Scope N_scope.

Import Qz30dc.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Theorem ordinary_rollback_catalog z rv ch h ac sk:
mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
has_word call(strlit "child")ch ->frame_record ch ->
child_access_rows call h ch ac sk ->child_message_links call ch msg ->
covered_reads dir lo ceiling owns call ->
evaluate(function_body guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call ->reg z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links (p & parts & records & zones & ix & Ptr & Frozen & Span) Run (Tables & Catalog).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)call)as(k & Work).
destruct(owned_access_rollback call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_ & Post & Keep & _ & hp & old & fresh & Layout & Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ call z _ (proj1 M) Run);vm_compute;reflexivity. }
split;[exact Post|].
pose proof(proj1 Layout)as HP;unfold heap_ptr_at in Ptr,HP;rewrite HP in Ptr;injection Ptr as <-.
refine(frozen_cold_catalog call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh [ac;sk]
ceiling parts records zones ix M Catalog Layout Cold _ (N.le_refl _) (Keys _) (Keys _) Dom Byte Frozen _).
- unfold heap_ptr_at;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End Qz3439.

Module Qz343a.
Import Qz162 Qz3385 Qz1957 Qz46 Qz436.
Import Qz4b Qze5 Qzc Qz10.
Import Qzefc Qzf0a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz454 Qz12c7 Qz195b Qz17b9 Qz34d Qz1c5 Qz2b2 Qze5 Qzd8a Qz2f0 Qz45b Qz45f Qz17 Qzee1 Qzed4 Qz2ff Qz1911 Qz31f Qz7e Qz9ff Qz461 Qz50 Qz51 Qz30db Qz2e8f Qz18a4 Qz1a3 Qz5 Qz1958 Qz123d Qz2b7 Qz189c.
Import Qz195e Qz1233 Qz100d Qz1c2b Qz1ea0 Qz288c.
Import Qz2e8b Qz2e8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz30dd Qz2e8a Qz1b3f Qz1d.
Import Qz3 Qz1 Qz1709 Qz202b Qz30de Qz2020 Qz30df Qz1960 Qz945 Qz1964.
Import extra.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Import Qz2f5 Qzde9 Qz1957.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.
Import Qz455 Qz1a83 Qz1972 Qz44c Qz454 Qz456 Qz342e Qz4d0 Qz2d9a.
Import Qz3 Qz95d Qz1 Qz12c7 Qz2b2 Qze5 Qz11f3 Qz11f4 Qz7f Qzd8a Qz45b Qz17 Qz1210 Qzed4 Qz10 Qz945 Qz196 Qz7e Qz30dc Qz1a73 Qz2020 Qz18a4 Qz1969 Qz11f2 Qz170c Qzdea Qz5 Qz67b Qz13ac Qzc Qz162 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import alignment.
Import Qz3436.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition reuse_case (call:S):=exists len cap,has_word call(strlit "n")len /\
eval call(gas_load(strlit "ev")216)=Some(ValWord cap) /\len<>n2w 0 /\w2n len<=w2n cap.

Lemma ordinary_retdata (x z:S) args body ls rt r ev:
mapped x ->active_child x ev ->frame_record ev ->empty_word x ->
Qz7e.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->step call z.
Proof.
intros M Ev Fr Ew Enter call Reuse Run Flow (Reg & Cold & Cache).
destruct Ew as(empty & Empty).
pose proof(proj1 Reg)as(hp & os & fs & warm & Layout).
change(owned_rollback_layout call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & Gr & _).
pose proof(ep_entry_body x _ args body ls rt (proj1 M) Enter)as B.
assert(Decl:ep_bodyof(strlit "set_retdata")=function_body guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(Qz13ac.entry_sok x _ args _ ls rt (proj1 M) Enter (strlit "n") One ltac:(vm_compute;reflexivity))as(val & N & Shape).
destruct(shaped_one val Shape)as(len & ->).
destruct(quiet_call_finishes_as_return x z (strlit "set_retdata") args (function_body guestFn_set_retdata) ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Arg:has_word call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(scratch_frame_slot_disjoint ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(decide(len=n2w 0))as[->|Nonzero].
+ destruct(clear_return_footprint call z ev empty rv Arg Ev Empty Run)as(Gl & W).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room call z hp M Ptr Dom Byte _ _ (conj Reg(conj Cold Cache))).
* now rewrite Gl.
* split;[intros;now rewrite Gl|intros a Low;apply W;apply Away;exact Low].
+ destruct(active_frame_read call ev 216 M Fr Ev ltac:(lia) eq_refl)as(cap & Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ refine(Reuse _ (ex_intro _ len(ex_intro _ cap(conj Arg(conj Cap(conj Nonzero ReuseCase))))) (conj Reg(conj Cold Cache))).
intros ->.
destruct(Qz1417.retdata_arguments x _ _ ls rt (proj1 M) Enter)as(src & size & Args & _ & N2).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg;exfalso;apply Nonzero;unfold ValWord in N2,Arg;congruence. }
pose proof(returned_retdata_body_length call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(fresh_retdata_body call z ev hp len cap rv (proj1 M) Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia) Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=grown_retdata_heap hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Keys,FLOOKUP_UPDATE|
unfold top,grown_retdata_heap,heap_next;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|
now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
split.
* refine(registered_table_heap_frame call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE.
* refine(packet_cache_open start call z hp top bs pl rows n bo arr tx log buf msg fence first packet Frame _ Cold Cache).
now rewrite Keys,FLOOKUP_UPDATE.
Qed.
End Driver.
End Qz343a.

Module Qz343b.
Import Qz162 Qz3385 Qz1957 Qz46 Qz436.
Import Qz4b Qze5 Qzc Qz10.
Import Qzefc Qzf0a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz454 Qz12c7 Qz195b Qz17b9 Qz34d Qz1c5 Qz2b2 Qze5 Qzd8a Qz2f0 Qz45b Qz45f Qz17 Qzee1 Qzed4 Qz2ff Qz1911 Qz31f Qz7e Qz9ff Qz461 Qz50 Qz51 Qz30db Qz2e8f Qz18a4 Qz1a3 Qz5 Qz1958 Qz123d Qz2b7 Qz189c.
Import Qz195e Qz1233 Qz100d Qz1c2b Qz1ea0 Qz288c.
Import Qz2e8b Qz2e8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz30dd Qz2e8a Qz1b3f Qz1d.
Import Qz3 Qz1 Qz1709 Qz202b Qz30de Qz2020 Qz30df Qz1960 Qz945 Qz1964.
Import extra.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Import Qz2f5 Qzde9 Qz1957.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.
Import Qz455 Qz1a83 Qz1972 Qz44c Qz454 Qz456 Qz342e Qz4d0 Qz2d9a.
Import Qz3436 Qz343a.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition ordinary_other (f:funname) (args:list(exp 64)) (call z:S) :=
if bool_decide(f=strlit "set_retdata") then
args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z
else if bool_decide(f=strlit "rollback_child_access") then
(~exists child,has_word call(strlit "child")child /\snapshot_covers(memory call)child 168 264 /\snapshot_covers(memory call)child 176 272) ->step call z
else if bool_decide(f=strlit "incorporate_child_on_success") then
forall parent,active_child call parent ->frame_record parent ->~empty_merge_input call parent ->step call z
else step call z.

Definition ordinary_heavy_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz34d.finish_body en site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
match classify_finish f with
|finish_other=>ordinary_other f args call z
|finish_stack|finish_copy=>G call ->finish_layout x f args
|_=>True end.

Theorem ordinary_writers_from_heavy (en:S):
mapped en ->empty_word en ->
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) ->
ordinary_heavy_writers en ->
ordinary_finish_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en.
Proof.
intros M Empty (kid & rec & parent & HeadActive & Cur & Par & Fk & Fp) Calls site f args x body ls rt r z Pick Lex Here Enter call Body End Time.
pose proof(Calls site f args x body ls rt r z Pick Lex Here Enter Body End Time)as Site.
destruct(classify_finish f);try exact Site.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
destruct(finish_frame_lexical en x site kid rec parent(proj1 M) HeadActive Cur Par Fk Fp Lex)as(ev & Active & Placed).
unfold ordinary_other in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
exact(ordinary_retdata start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room x z args body ls rt r ev Mx Active Placed (reached_global_word _ _ _ _ _ At Empty) Enter Site Body End).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+ apply bool_decide_spec in UndoAccess;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside (matched_access_frame call z child rv Mx Ch Ac St Body) Body).
* exact(Site Different).
+ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success;[|exact Site].
apply bool_decide_spec in Success;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") args body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
destruct(classic(empty_merge_input call ev))as[Zero|Other].
2:{ exact(Site ev Active Placed Other). }
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside (proj1(empty_registered_merge call z ev rv Mx Active Placed Zero Body)) Body).
Qed.
End Driver.
End Qz343b.

Module Qz343c.
Import Qz30fd.
Import Qz18a0 Qz189c.
Import Qzfd0.
Import Qz3437 Qz2e8b.
Import Qzf3e Qz17bb Qz1a2.
Import Qz3431 Qz18f8 Qzd62 Qzd6b Qzd68.
Import Qz3438 Qz3439 Qz326c Qzf0a Qz19a2 Qz2b72 Qz12c7.
Import Qz1f55 Qzf43 Qz1c6 Qz51.
Import Qzed7 Qz31f Qz45f Qzed4 Qz1960 Qz945.
Import Qz195b Qz17b9 Qz1c2b Qz1ea0 Qz100d Qz2020 Qz30df Qz30dd Qz1b3f Qz202b Qz30de Qz1709 Qz1964.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz326a Qz326b Qz204d Qz201a Qz201d Qz1c51 Qz195c Qz288c Qzf4e Qz2ff9 Qz4ac Qz60f Qz4b Qz22 Qzedb.
Local Opaque guestAst.
Import Qz343b Qz343a Qz3388 Qz1211.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_rows_with (pub:S->Prop)(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz34d.finish_body en site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
classify_finish f=finish_other ->f<>strlit "set_retdata" ->
if bool_decide(f=strlit "rollback_child_access") then
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
G call ->covered_reads dir (w2n arr+128) (w2n tx) owns call /\
(forall kid,active_child en kid ->child_message_links call kid msg)
else if bool_decide(f=strlit "incorporate_child_on_success") then
forall ev,active_child call ev ->frame_record ev ->~empty_merge_input call ev ->G call ->
G z
else if bool_decide(f=strlit "state_restore") then
G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first call
else f=strlit "create_finish" ->G call ->forall v,r=Some(panSem.Return v) ->
(forall kid rec,active_child en kid ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
payment_creation_record en bs tx msg fence first kid rec) /\
caller_table_links en /\pub call.

Definition ordinary_row_writers :=
ordinary_rows_with (ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Lemma ordinary_rows_resolve (pub:S->Prop) (en:S):
mapped en ->ordinary_rows_with pub en ->
(forall call,reached Qz34d.finish_body en (function_body guestFn_create_finish) call ->pub call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
ordinary_row_writers en.
Proof.
intros M Rows Resolve site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"));[exact Req|].
destruct(bool_decide(f=strlit "incorporate_child_on_success"));[exact Req|].
destruct(bool_decide(f=strlit "state_restore"));[exact Req|].
intros Name Live v Ret;destruct(Req Name Live v Ret)as(Rec & Links & Pub).
split;[exact Rec|split;[exact Links|];apply Resolve;[|exact Pub]].
subst f;pose proof(lreach_reached _ _ _ _ Lex)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(reached_child _ _ _ _ _ _ Visit (site_child site _ args x _ ls rt Here Enter)).
Qed.

Definition ordinary_parent_layout (fin:S) child rec parent prev:=
finish_entry_facts fin child rec parent prev /\gas_cell fin parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)).

Lemma ordinary_writers_from_rows fin child rec parent prev:
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
ordinary_parent_layout fin child rec parent prev ->
ordinary_row_writers fin ->
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns fin.
Proof.
intros Base Bounds Room (Facts & Zero & Creation) Rows.
assert(Bs:owns bs 80)by(apply Base;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Base;left;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
pose proof Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut.
destruct(classify_finish f)eqn:Kind;try exact Logic.I.
- pose proof(classify_stack _ Kind)as Name;subst f;intros _;unfold finish_layout;rewrite Kind.
destruct(finish_push_writable_room fin x site args rec parent prev hp ew H1 H3 H5 H7 H11
(or_introl Zero) H10 H9 H15 H16 H17 H31 H32
(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap) end)
H34 H35 Lex Here)as(Parent & _ & Write).
exists parent;auto.
- pose proof(classify_copy _ Kind)as Name;subst f;intros _;unfold finish_layout;rewrite Kind.
exact(finish_copy_extent x z args body ls rt r (path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex)) Enter Eval End
(saved_finish_copy_above fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- destruct(decide(f=strlit "set_retdata"))as[->|Diff].
2:{ pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
2:{ assert(Name:f=strlit "create_finish").
{ apply NNPP;intro No.
assert(Other:f<>strlit "state_restore")by(intros ->;discriminate Undo).
pose proof(other_light f Allow Kind Other No)as Light.
unfold light_call in Light;rewrite Roll,Merge in Light.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret;[apply bool_decide_spec in Ret;contradiction|discriminate]. }
subst f;change(G call ->G z);intro Live.
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
destruct(finish_frame_lexical fin x site child rec parent (proj1 H1) H2 H3 H4 H6 H7 Lex)as(ev & Active & Placed).
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
refine(ordinary_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z ev r Mx (Base _ _ (or_intror(conj eq_refl eq_refl))) Room Active Placed _ Eval End Cut Live).
intros v Ret;destruct(Req eq_refl Live v Ret)as(Record & Links & Publish).
destruct(payment_creation_at_finish fin x site args rec child bs tx msg fence first _ ls rt
(proj1 Mx) H3 H2 (Record child rec H2 H3) Lex Here Enter)as(Child & Key).
change(active_child x child)in Child;unfold active_child in Active,Child.
rewrite Active in Child;injection Child as <-;refine(conj Key(conj _ Publish)).
destruct(Record ev rec H2 H3)as(kind & pm & Tag & Field & _).
destruct(payment_creation_caller fin x site args rec kind ev pm H3 Tag H2 Field Lex Here)
as(_ & _ & Frame & _).
exact(caller_table_links_frame fin call Frame Links). }
apply bool_decide_spec in Undo;subst f.
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "state_restore") args body ls rt r
(proj1 Mx) restore_quiet Enter Eval End)as(rv & ->).
assert(B:body=function_body guestFn_state_restore)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;change(G call ->G z);intro Live.
exact(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z rv Mx Base Bounds Eval Live (Req Live)). }
apply bool_decide_spec in Merge;subst f;exact Req. }
apply bool_decide_spec in Roll;subst f.
change((~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->G call ->G z).
intros Different Live.
destruct(Req Different Live)as(Limit & Links).
destruct(rollback_site_rows fin x child rec parent prev site args body ls rt Facts Lex Here Enter Different)
as(Ch & _ & h & ac & sk & Access & _).
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r
(proj1 Mx) ltac:(vm_compute;reflexivity) Enter Eval End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;destruct Live as(Reg & Cold & Cache).
split.
- exact(ordinary_rollback_catalog call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (w2n arr+128) (w2n tx) z rv child h ac sk Mx Bs Tx Msg Ch H6 Access (Links child H2) Limit Eval Reg).
- exact(ordinary_access_cache start call z bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv
Mx Ch H6 Access (Links child H2) Eval Cold Cache). }
change(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->G call ->G z).
intros Nonliteral (len & room & Arg & Read & NZ & Fits).
destruct(finish_frame_lexical fin x site child rec parent (proj1 H1) H2 H3 H4 H6 H7 Lex)as(ev & Active & Placed).
pose proof(nonliteral_capacity fin x site args rec parent ev H1 H3 H5 H7 Zero H31
(fun ds a T E R=>proj1(H32 ds a T E R)) Creation H34 Lex Here Active Nonliteral)as Empty.
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
rewrite(Qz1211.retdata_parent_read call ev 216 _ Mx Placed Active ltac:(cbn;auto) Empty)in Read.
injection Read as <-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia.
Qed.
End Driver.
End Qz343c.

Module Qz343d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1c51 Qz1e9f Qz1ea0 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz2be Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197.
Open Scope N_scope.
Import Qz1ea1 Qzefc Qz1709 Qz1963 Qzf4b Qz1aca Qz479 Qz8c Qzc Qz10 Qze1d Qz9fd Qzdeb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1ea2.
Lemma creation_record_locals {F}(e sn:state 64 F) rec kind pm:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 16=panSem.Word kind ->gas_cell e rec 40=panSem.Word pm ->
lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->
has_word sn(strlit "kind")kind /\has_word sn(strlit "msg")pm.
Proof.
intros Cur Tag Field R.
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.

change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev2 with eval ?s _=Some ?a =>
assert(T:a=ValWord kind)by(apply(record_value s rec 16 kind a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2]) end.
subst v2.
lazymatch type of Ev3 with eval ?s _=Some ?a =>
assert(T:a=ValWord pm)by(apply(record_value s rec 40 pm a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3]) end.
subst v3.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End Qz343d.

Module Qz343e.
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
Import Qzd6b Qz18a0 Qz2464 Qz21eb Qz2466 Qz2467 Qz2463 Qz2759 Qz275a Qz2465 Qz2468 Qz1a59 Qz1a6b Qzd62 Qzdb Qz3 Qz1 Qz1a6f Qz18f8 Qz2462 Qz48c Qz486 Qz44f Qz34d Qz1733 Qz46 Qze5 Qz2f1 Qz2e3 Qzd8a Qz324 Qz260 Qz17 Qz2e4 Qz7e Qz50 Qz51 Qz3249 Qz3248 Qz324a Qz3245 Qz1a7e Qz2ea8 Qz3079 Qz307d Qz1b90 Qz1684 Qz5 Qz2cd Qz2d4 Qz189c.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz18a0 Qzd62 Qz455 Qz18f8 Qz1735 Qz191e Qz17 Qz50 Qz30fa Qz1a7e Qz30ef Qz5 Qz67b Qz162 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz30fd Qz3264 Qz30f6 Qz40a Qz13e7 Qz2a5 Qz1a6b.

Import Qz21eb Qzf0a Qz1a7f Qze5 Qz44f Qzdb Qz3265 Qz323d Qz7e ProtectedGlobal Qz1 Qz2f5 Qz13e5.

Import Qz1aa7 Qzf0b Qz1d6f.
Lemma caught_creation_covered (s sn en z h last t:T) child err empty
bs pl rows n bo arr tx log buf dir msg fence first floor (owns:word 64->N->Prop):
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
child_message_links s child msg ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first s ->
runtime_tables_owning s bs tx msg fence first owns ->
covered_reads dir (w2n arr+128) (w2n tx) owns s ->
state_frame sn=state_frame s ->evaluate(creation_finish_prefix,sn)=(None,t) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
gas_cell t child 160<>panSem.Word(n2w 0) /\
covered_reads dir (w2n arr+128) (w2n tx) owns t /\child_message_links t child msg.
Proof.
intros M Fr Act Empty Links Bounds Child Start Rt Read Eq Whole Pre Run Caught Err Handler End.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(recovery_held s h child bs tx msg fence first owns Fr Fee Rt)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
assert(Op:operand_heap s h).
{ pose proof Fee as(G & D & B & W0);exact(conj G(conj D(conj B(recovery_low _ _ _ Fr Fee)))). }
destruct(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first s h floor M Bounds Start Op)
as(_ & addr & prior & State & Floor).
destruct(handler_replay_path h u Mh Restore)as(e & w & Fe & W & Fl).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(caller_table_links_frame h e Fe (Lh Links))as Le.
pose proof(rollback_live_p_frame h e bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first prior Fe State)as Live.
pose proof(rollback_live_p_live e bs pl rows n bo arr tx first log(n2w 0) addr (BuilderKeyBuffer buf) msg fence first prior Live)as Old.
destruct(payment_restore_iterations e w bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)
as(_ & _ & Protected & Reserve & Pass).
pose proof(epilogue_trans h e u (epilogue_frame h e Fe)
(epilogue_trans e w u Protected (epilogue_frame w u Fl)))as High.
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
split.
{ rewrite (f_equal(fun st=>gas_cell st child 160)End:gas_cell t child 160=gas_cell last child 160),Flag.
intro Bad;injection Bad as Eq0;exact(NZ Eq0). }
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }


pose proof(owning_state_frame w u bs tx msg fence first owns Fl
(Reserve owns (owning_state_frame h e bs tx msg fence first owns Fe Rh)))as Ru.
destruct(recovery_held u t child bs tx msg fence first owns Fr Change Ru)as(_ & Final & _ & Transfer).
split.
2:{ apply Transfer;exact(child_message_links_frame w u child msg (f_equal memory Fl)
(journal_message_links e w bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first child
Old Protected Pass Fr (child_message_links_frame h e child msg (f_equal memory Fe) (Chh Child)))). }
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Byte & _).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & Max & _ & Tx & Fence & Msg & Fit & _) & _).
refine(covered_band dir tx _ owns sn t Ms (covered_same _ _ _ _ s sn Eq Read) _ Dom Byte _ _ _).
- intros low Ptr.
assert(He:heap_ptr_at e low).
{ change(heap_ptr_at(state_frame e)low);rewrite Fe;change(heap_ptr_at h low).
unfold heap_ptr_at;rewrite Keys;change(heap_ptr_at(state_frame s)low);now rewrite <-Eq. }
unfold heap_ptr_at in He,H;rewrite H in He;injection He as <-.
destruct(proj2(proj2(proj2 High)) (w2n hp)(ex_intro _ hp(conj (eq_trans (f_equal (fun g=>FLOOKUP g(strlit "heap_ptr")) (f_equal (@globals 64 _) (eq_sym Fe))) H)(conj(N.le_refl _)Max))))as(top & Stop & G & _).
exists top;split;[unfold heap_ptr_at;rewrite(proj1 Change);exact Stop|exact G].
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Whole);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Whole);vm_compute;reflexivity.
- intros b len O _ Bound p Cell.
pose proof Rt as(top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sizes).
destruct(Sizes b len O)as(L & Size & _).
assert(Below:forall q,heap_ptr_at e q ->w2n b+len<=w2n q).
{ intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first prior b len
Live Floor Le Bound)as Group.
exact(eq_trans(Final b len O p Cell)(eq_trans(f_equal(fun a=>memory a p)Fl)
(eq_trans(proj2(Pass b len (fun _=>False)L Size Below Group)p Cell)
(eq_trans(f_equal(fun a=>memory a p)Fe)(eq_trans(First b len O p Cell)(f_equal(fun a=>memory a p)(eq_sym Eq))))))).
Qed.
End Qz343e.

Module Qz343f.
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
Import Qzd6b Qz21c2 Qz2765 Qz2467 Qz2751 Qz2503 Qz1a59 Qz1a6b Qz2397 Qz2304 Qz1f55 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qz44f Qz34d Qz46 Qze5 Qzd8a Qz17 Qz7e Qz50 Qz51 Qz3249 Qz324b Qz3246 Qz3248 Qz2e8a Qz2e8c Qz1a74 Qz2ea8 Qz1b90 Qz1b0a Qzd6c Qz1a51 Qz5 Qz67b Qz2cd Qz2d4 Qz256b Qz162 Qzde9 Qz189c Qz4b.
Import Qz9ec Qz3057.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.

Import Qz3257 Qz3253.
Lemma normal_creation_clean (en mid last:T) child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
evaluate(Qz34d.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
gas_cell mid child 160=panSem.Word(n2w 0).
Proof.
intros M A Fr (fp & top & Fp & Sp & Le & Top) Links Owned Room Reg Publish Run Time Ret (target & Read & Above0 & Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp & os & fs & ws0 & H & Al & Cap & _).
destruct(returned_setter_credit en en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Debit & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }

destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
assert(Tgt:payment_code_target bs tx msg fence first x).
{ rewrite (Msg Above0),Read in Cell;injection Cell as ->.

destruct(payment_reserved_query en bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_return_time _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Low:scratchStart<=w2n(child+n2w 160)%w).
{ destruct Fr as(L & Roof & _);rewrite frame_slot_offset by lia;lia. }
assert(Order:history_order x (child+n2w 160)%w).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|].
destruct Fr as(L & Roof & _);rewrite frame_slot_offset by lia;lia. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)
(conj Rx(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links))
_ Low Order)as(_ & Keep).
unfold gas_cell;rewrite(f_equal fst MG:memory mid=memory y),Keep;exact Zero.
Qed.
End Qz343f.

Module Qz3440.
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
Import Qzd6b Qz21c2 Qz2765 Qz2467 Qz2751 Qz2503 Qz1a59 Qz1a6b Qz2397 Qz2304 Qz1f55 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qz44f Qz34d Qz46 Qze5 Qzd8a Qz17 Qz7e Qz50 Qz51 Qz3249 Qz324b Qz3246 Qz3248 Qz2e8a Qz2e8c Qz1a74 Qz2ea8 Qz1b90 Qz1b0a Qzd6c Qz1a51 Qz5 Qz67b Qz2cd Qz2d4 Qz256b Qz162 Qzde9 Qz189c Qz4b.
Import Qz9ec Qz3057.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.

Import Qz3257 Qz3253.

Import Qz343d Qz343e Qz343f Qz323d Qz30fd Qz100d Qz2e8b Qz2466 Qzf0a Qz204d.

Lemma clean_creation_covered (en sn mid last:T) child rec parent prev result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
finish_entry_facts en child rec parent prev ->
payment_finish_frames en bs tx msg fence first ->history_order en child ->
creation_journal_bounds bs tx log bo arr floor ->
caller_table_links en ->child_message_links en child msg ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first en ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
evaluate(Qz34d.finish_body,en)=(result,last) ->lower<=clock last ->
lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
gas_cell sn child 160=panSem.Word(n2w 0) ->has_word sn(strlit "child")child ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid child 160<>panSem.Word(n2w 0) ->
covered_reads dir (w2n arr+128) (w2n tx) owns mid /\child_message_links mid child msg.
Proof.
intros Facts (ev & slot & p & Ev & Slot & _ & _ & _ & kind & pm & Tag & Field & Target)
Order Bounds Links Child Seed Owned Room Reg Read Publish Body Cut Lex Eq K Zero Ch Run Fail.
destruct Facts as(_ & _ & _ & empty & _ & _ & _ & _ & _ & M & A & Cur & _ & _ & Fr &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _).
unfold active_child in Ev;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Slot;injection Slot as <-.
destruct(creation_record_locals en sn rec kind pm Cur Tag Field Lex)as(Kind & Msg).
unfold has_word in Kind;rewrite K in Kind;injection Kind as <-.
destruct(deposit_frames _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) (proj1 M) K Ch Msg Zero Run)
as(d & done & Site & C & N & Same & [(rv & Exec & End)|(err & h & final & Exec & _ & Err & H & Handler & End)]).
- exfalso;apply Fail.
assert(Z:gas_cell en child 160=panSem.Word(n2w 0))by(exact(eq_trans (f_equal(fun a=>gas_cell a child 160)(eq_sym Eq)) Zero)).
refine(normal_creation_clean en mid last child pm result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M A Fr Order Links Owned Room Reg Publish Body Cut _ (Target eq_refl Z)).
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exact(proj2(caught_creation_covered en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Fr A Empty Links Bounds Child Seed (proj1 Reg) Read Eq Run (eq_trans Same Eq) Exec H Err Handler End)).
Qed.
End Qz3440.

Module Qz3441.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cb6 Qz1cba Qz1ef2 Qz20b3 Qz20b7 Qz20b6 Qz20cd Qzdb Qz2f5 Qz160b Qz1b19 Qzd91 Qz1bf Qz1b3c Qz1b09 Qzd8a Qz113c Qz11fa Qz17 Qz13a3 Qz90 Qz2ff Qz7e Qz50 Qz160c Qz5 Qz67b Qz1d Qz162 Qz5f.
Import Qz20fd Qz1f40 Qz1f4f Qz2e71 Qz30ef Qz1cc4 Qz1f52.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Import ListNotations.

Import Qz2157 Qz21b1 Qz1b90.

(* A suspended parent may have moved either collection to the heap.
   Cache arrays above the message use the packet gap, earlier arrays
   use the end of their segment. *)
Definition extra_cache_word {F}(s:state 64 F) (bs a:word 64):=
w2n a+8<=w2n bs \/
exists world item b len,live_cache s world item /\cache_regions world item b len /\contained_word b len a.

Lemma packet_avoids_cache {F}(s:state 64 F) bs tx msg fence first frames parent previous ws item hp:
heap_ptr_at s hp ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
reserved_chain s bs tx msg fence first frames ->List.In(parent,previous)frames ->
reserved_log s bs tx msg fence first parent ->packet_cache_gap msg s frames ->
(forall a,extra_cache_word s bs a ->w2n a+8<=w2n hp) /\
(forall base size,packet_allocations s parent base size ->
forall a,extra_cache_word s bs a ->w2n a+8<=w2n base \/w2n base+size<=w2n a).
Proof.
intros Hp Bs End Live Placed Loc (owns & Reg & Held) In Log Gap.
pose proof(proj2(cache_slot_below_block s ws bs item Live Placed))as Floor.
split.
- intros a [Early|(w & q & b & len & L & R & W)];[lia|].
destruct L as(h & H & _ & _ & Ws & C).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(cache_regions_fit s hp w q Ws C b len R)))as Fit.
unfold contained_word in W;lia.
- intros base size Alloc a A.
assert(Above:w2n msg+176<=w2n base).
{ destruct Alloc as[Seg|(l & cap & Slot & D & K & Sm & Low & _)].
- exact(proj2(Held parent previous In base size Seg)).
- exact(proj1(Log l base cap Slot D K Sm Low)). }
destruct A as[Early|(w & q & b & len & L & R & W)];[lia|].
destruct(live_cache_unique s ws item w q Live L)as[-> ->].
unfold contained_word in W;destruct R as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b len Seg)))as[High|Before];[|lia].
specialize(Gap ws item Live parent previous In base size Alloc b len Seg High).
unfold segment_apart in Gap;lia.
Qed.
End Qz3441.

Module Qz3442.
Import Qz11d3.
Import Qz3240 Qz11fa Qz170c.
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
Import Qz2f9 Qz1f4f Qz1f4d Qz1f4e Qz3 Qz1 Qz1964 Qz12c7 Qz2bc Qze5 Qz1b09 Qzd8a Qz203b Qz11f8 Qz45b Qz11fc Qz17 Qzed4 Qz1adc Qz945 Qz1adf Qz31f Qz7e Qz30e0 Qz18a4 Qz1b90 Qz5 Qz100d Qz1ae7 Qz1ad9 Qz479 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzef9 Qz306e Qz3054.
Import extra.
Import SourceSemantics.

Import Qzd6b Qz18a0 Qz1a59 Qzd62 Qz2b2 Qzedb Qz2ea9 Qz3060 Qz18bb Qzd6c Qz9ec Qz6b0.
Import Qz3441 Qz30ef Qz329b Qz1f52 Qz1ae6.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma ordinary_success_cells(u z:state 64 F) child parent ls rv hp old fresh warm:
let en:=set_locals ls(dec_clock u)in
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->
has_word u(strlit "child")child ->has_word en(strlit "child")child ->
active_child u parent ->empty_word u ->lookup_handles u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
history_parent_packet bs tx msg fence first u parent ->
(forall previous,packet_cache_gap msg u [(parent,previous)]) ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
owned_rollback_layout en bs tx msg fence first hp old fresh warm owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached incorporate_success_call u(function_body guestFn_incorporate_child_on_success)en ->
evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->
forall watch,beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence watch \/extra_cache_word en bs watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles (previous & rest & Pl & Cur & Pk & C & Logs) Clear (world & item & Loc & Placed & Live & _) Rows Cover Visit Run.
assert(Stack:startup_stack u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:indexed_stack_state u parent previous bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)by exact(conj Stack Handles).
assert(L:indexed_lookup_layout u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr & Al & Max & _).
refine(runtime_lookup_layout_frame en u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm
_ Ptr Al (conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)).
destruct Rows as(H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold runtime_lookup_layout;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(reserved_log_facts u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first parent previous Fr Pk FM
ltac:(change(w2n hp<=scratchStart)in Limit;lia) Logs)as(Own & Floor).
pose proof Layout as(_ & _ & _ & BsEnd & _).
assert(Single:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ destruct C as(other & Tabs & Frames);exists other;split;[exact Tabs|].
intros p r [Eq|[]];apply (Frames p r);left;exact Eq. }
destruct(packet_avoids_cache u bs tx msg fence first [(parent,previous)] parent previous world item hp Ptr
ltac:(lia) ltac:(lia) Live Placed Loc Single (or_introl eq_refl) Logs (Clear previous))as(Fit & ApartPacket).
set(R:=fun a=>beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence a \/extra_cache_word en bs a).
assert(Sites:owned_merge_log u parent R /\repayment_union_sites u R).
{ refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
((parent,previous)::rest) C (or_introl eq_refl) Pk M Fr Gap Ch I Own Floor hp old fresh warm L
(extra_cache_word en bs) R (fun a A=>A) Fit _ _).
- intros l d cap Slot D K Sm H;apply ApartPacket;right;exists l,cap;auto 8.
- intros b len Seg;apply ApartPacket;now left. }
destruct Sites as(Log & Union).
assert(Entry:owned_merge_log en parent R).
{ destruct Log as(l & data & count & cap & Slot & Vec & Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(success_layout_away u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [[B|B]|A];[|left;lia|left;exact(Fit a A)].
exact(parent_log_band u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm parent Layout Fr a B). }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[[Read| ->]|Early]|A].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all: try pose proof(Fit a A).
all: change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|lia]|
apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]]. }

exact(success_body_owned_log_frame u en z parent child hp rv R M Visit Fr Gap (proj1(proj1 I)) (proj1(proj1 I)) Ch'
Ptr Limit Band (or_introl(or_introl(or_intror eq_refl))) Away Entry Union Run).
Qed.


End Body.
End Qz3442.

Module Qz3443.
Import Qz6b5 Qzd6c.
Import Qz889 Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qz18af Qzefa Qzd66 Qz1444 Qzc2d Qz9f7 Qz2d9d.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd6b Qz18a0 Qzd62 Qzdb Qz3 Qz4ac Qz18f8 Qz1ce2 Qz1b61 Qz2d8f Qz12c7 Qzd68 Qz13ae Qz436 Qz46 Qze5 Qz2d9f Qz2da1 Qz13af Qz7f Qzdf8 Qzd8a Qz22 Qzd57 Qz2f0 Qz45b Qz17 Qz944 Qz6d1 Qz2ff Qz60f Qz2e4 Qz67e Qzd63 Qz945 Qz2ee Qz1177 Qz19d Qz31f Qz7e Qz2d9c Qz50 Qz1a74 Qz338b Qz338c Qz18f3 Qz18a4 Qz18a9 Qz1b30 Qz18be Qz2d9d Qz2d9e Qz1c44 Qz1a3 Qz5 Qz67b Qz1d Qz162 Qzde9 Qz13b2 Qz1a2 Qz1b2f Qz1830 Qz189c.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import Qz3388 Qz3390 Qz329b Qz1915 Qz1e76 Qz1eef Qzd6b Qzf0b Qz50.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz2d9d Qz18ee Qz3391 Qz2da4.


Import Qz11fa Qz1758 Qz2c92 Qz18bb Qz15ee Qz162.

Definition lookup_kept (s t:S) bs tx msg (owns:word 64->N->Prop):= (forall h old fresh warm,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s h owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).

Lemma commit_rows_lookup (s t:S) bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->
heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
lookup_kept s t bs tx msg owns ->
commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Ptr Top Span D B Ts Keep Read (Storage & bound & Hb & Seed).
destruct(runtime_group_snapshot s bs tx msg fence first h owns R Ptr)as(os & fs & ws & Bl & Tx & Warm & Gr & _).
pose proof(Read h os fs ws Ptr Bl Tx Warm Gr)as Rows.
pose proof R as(h0 & _ & _ & _ & H & _ & _ & Bt & Tf & _).
unfold heap_ptr_at in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
split.
{ refine(carried_storage_before s t tx fence Storage D Ts _);intros;apply Keep;lia. }
exists top;split;[exact Top|refine(raise_account_row t tx h top _ Span)].
apply(creation_account_row_frame s t tx h Seed D B).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt h);pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique s h h q r Rq (fresh_instance_is_reusable s h r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg(conj Lo Hi))).
Qed.

Theorem transfer_fields_lookup (s t:S) bs tx msg fence first addresses h top frame (reg:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first reg ->
heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
lookup_kept s t bs tx msg reg ->gas_cell t frame 112=gas_cell s frame 112 ->
transfer_fields s msg tx fence frame addresses ->transfer_fields t msg tx fence frame addresses.
Proof.
intros R H T Span D B Ts Low Read Link (C & Slot & Src & Dst).
split;[exact(commit_rows_lookup s t bs tx msg fence first reg h top R H T Span D B Ts Low Read C)|].
split;[now rewrite Link|].
destruct(runtime_group_snapshot s bs tx msg fence first h reg R H)as(os & fs & ws & Bl & Tx & Warm & Gr & _).
pose proof(Read h os fs ws H Bl Tx Warm Gr)as Rows.
pose proof R as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
assert(Word:forall i,i<=168 ->gas_cell t msg i=gas_cell s msg i).
{ intros i Hi;unfold gas_cell;apply Rows;right;right;left;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
rewrite(Word 16 ltac:(lia)),(Word 32 ltac:(lia));auto.
Qed.
End Qz3443.

Module Qz3444.
Import Qz21b1.
Import Qz13e7 Qz14e7.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.

Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Import Qz3268 Qz3265.
Import Qz1ccc Qz333d Qzd62 Qzd6b Qz16f4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz9fd Qz15ba Qz1cba Qz1eef Qz329b Qz3385 Qz20dc Qz1f40 Qz12ff Qz32c5 Qzc31.
Import Parameters.


Import Qz3443 Qz2c92 Qz1a59 Qz18bb.
Import Qz1914.
Import Qz3441.
Lemma success_cache_kept (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet
:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,extra_cache_word s bs a ->memory t a=memory s a) ->
preserves_reservations s t bs tx msg fence first ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Keep Frame
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
assert(New:live_cache t world item).
{ exists top;refine(conj Top(conj Al(conj(proj2 Grow)(conj Low
(cache_regions_frame s t hp top world item Old (proj1 Grow) W Dom Byte _))))).
intros b len a Reg C;apply Keep;right;exists world,item,b,len;auto. }
assert(P:cache_placed t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;left;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz3444.

Module Qz3445.
Import Qz11d3.
Import Qz3240 Qz11fa Qz170c.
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
Import Qz2f9 Qz1f4f Qz1f4d Qz1f4e Qz3 Qz1 Qz1964 Qz12c7 Qz2bc Qze5 Qz1b09 Qzd8a Qz203b Qz11f8 Qz45b Qz11fc Qz17 Qzed4 Qz1adc Qz945 Qz1adf Qz31f Qz7e Qz30e0 Qz18a4 Qz1b90 Qz5 Qz100d Qz1ae7 Qz1ad9 Qz479 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzef9 Qz306e Qz3054.
Import extra.
Import SourceSemantics.

Import Qzd6b Qz18a0 Qz1a59 Qzd62 Qz2b2 Qzedb Qz2ea9 Qz3060 Qz18bb Qz9ec Qz6b0.
Import Qz3442 Qz3444 Qz30ef Qz329b Qz3385 Qz1cb6 Qz13e7.
Import Qz1961 Qz1b38 Qz1b39 Qz1914 Qz1b3a Qz18a4 Qzd6c Qz9fd Qz67b Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz2ff Qz31f Qz100d Qz1 Qz12c7 Qzdb Qze5 Qz4b Qz39b Qz162 Qz3.
Open Scope N_scope.
Import Qz1914 Qz1ad8 Qz72 Qz172 Qzd8a Qz2bc Qz2f5 Qz1b37.
Import Qz1b3e Qz1ae7 Qz1ae6 Qz479 Qz46 Qz2f4 Qz1b3b.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++success_heap_helpers).
Local Example body_checks:arena_check success_heap_table success=true /\
forallb(fun key=>forallb(Qz2f5.entry_ok key merge_allow)(functions guestAst) &&
Qz2f5.keeps_key key merge_allow success)log_registered_keys=true.
Proof. vm_compute;split;reflexivity. Qed.


Import Qz3240 Qz3268 Qz30fd Qz1a3 Qz4b Qz3241 Qz204d Qz1ea2 Qz2f0 Qz11d3 Qz170c Qz18bb.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma ordinary_success (start en x z:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r:
finish_entry_facts en child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
Qz7e.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links call ->
covered_reads dir (w2n arr+128) (w2n tx) owns call ->
forall ev,active_child x ev ->
(frame_record ev ->history_parent_packet bs tx msg fence first x ev) ->
(forall previous,packet_cache_gap msg x [(ev,previous)]) ->
creation_cache call bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start call bs arr tx msg fence first packet ->
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
creation_cache z bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet Clear Cold Exit.
destruct Facts as(_ & _ & _ & ew & _ & _ & _ & _ & _ & M & Ev & Cur & _ & Slot & _ & Placed & Low & High & _ & _ & _ & _ & _ & _ & _ & Emp & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:has_word x(strlit "child")child /\active_child x parent /\site=incorporate_success_call).
{ destruct(finish_incorporate_message_reach en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(finish_incorporate_creation en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child en ds P);exact Ev.
- split;[unfold has_word;rewrite(dispatch_child en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch & Actual & ->).
unfold active_child in Actual,Active;rewrite Actual in Active;injection Active as <-.
destruct Here as(_ & <-).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") _ body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
assert(Name:has_word call(strlit "child")child).
{ pose proof Enter as(vs & A & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & _).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:lookup_handles x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ exact(preserve_reservations_frame call x bs tx msg fence first eq_refl _
(runtime_table_restriction call bs tx msg fence first owns _ Cover (proj1(proj1 R)))). }
split.
- exact(receipt_lookup_indexes x _ _ _ _ _ _ _ _ _ _ _ _ Rx (caller_table_links_frame call x eq_refl (proj2 R)) KeyGap).
- split.
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp & old & fresh & warm & L).
change(owned_rollback_layout call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Lim & _).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached incorporate_success_call x success call)by exact(reached_child _ _ _ _ _ _ (reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(checked_success_heap_growth success call z hp _ (proj1 body_checks) Mx H Al Lim Body Logic.I)as(top & Stop & Align & Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(ordinary_success_cells bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles (Packet Placed) Clear Cold L Cover Visit Body)as Keep.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intros key Inc;pose proof(proj1(forallb_forall _ _)(proj2 body_checks)key Inc)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qz2f5.run_keeps_key key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body). }
split.
- exact(proj1(success_registered_cells call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent
Mx L (proj1 R) (proj2 R) Reads Stop Align Grow Keys Dom Byte (fun a A=>Keep a (or_introl A)))).
- refine(success_cache_kept start call z hp top bs pl rows n bo arr tx log buf msg fence first packet
H Stop Align Grow Dom Byte (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) _
(fun a A=>Keep a (or_intror A)) _ Cold Exit).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (success,call) (proj1 Mx) eq_refl _ _ Body).
+ refine(layout_reservations call z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp top old fresh warm _
Stop Align Grow (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte _).
* destruct L as(Ptr & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold runtime_lookup_layout;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros q I0;destruct(proj1 Gr q I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg).
* intros a A;apply Keep;left;left;left;left;exact A.
Qed.
End Body.
End Qz3445.

Module Qz3446.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1ea0 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz2be Qz487 Qz2bc Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197.
Import Qz1ea1 Qz1b Qz1c51 Qz1ea2 Qz50.


Import Qz201e Qz1e9f Qz201d Qz485 Qz47f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma merge_creation_clean {F}(e u:state 64 F) q args child:
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "incorporate_child_on_success")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
gas_cell u child 160=panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(dispatch_unique e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.

lazymatch type of P with lreach _ _ _ ?d=>
assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(dispatch_child e d P);exact Active)
end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
lazymatch type of ATest with eval ?y _=_ =>
assert(K:has_word y(strlit "child")child)by
(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);
change(eval y(Cmp asm.NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;
cbn[eval]in ATest;
destruct(eval y(child_gas_load 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;
pose proof(read_cell_word _ _ _ _ (Qz1.increment_eval y _ _ (n2w 160) K) E)as W
end.
injection ATest as <-;cbn[word_cmp]in Failed.
destruct(bool_decide(err=n2w 0))eqn:Z.
+ apply bool_decide_spec in Z;subst err;exact W.
+ vm_compute in Failed;discriminate.
Qed.
End Qz3446.

Module Qz3447.
Import Qz31f.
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
Import Qz18a0 Qzd62 Qz455 Qz18f8 Qz1735 Qz191e Qz17 Qz50 Qz30fa Qz1a7e Qz30ef Qz5 Qz67b Qz162 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz30fd Qz3265 Qz13e7 Qz2ff Qz1a3 Qz100d Qz1ea0 Qz34d Qz44f Qz203b Qz2039 Qzdf8 Qzf02.
Import Qz3266 Qz1175 Qzdb Qze1d Qz1173 Qz1158.
Import Qz3446.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered := (covered_reads dir lo (w2n tx) owns).


Lemma switch_caller (s t:state 64 F):
mapped s ->mapped t ->be t=be s ->memory t=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
caller_table_links s ->caller_table_links t.
Proof.
intros M X Byte Mem Keys Links bs0 tx0 B T.
pose proof(eq_trans(proj2 X)(eq_sym(proj2 M)))as Dom.
rewrite Keys in B,T by discriminate.
destruct(Links bs0 tx0 B T)as(Fl & Fields & hp & r & H & (D & Cell) & R & W).
split;[apply(transaction_field_floor_frame s t tx0 Fl);intros;unfold gas_cell;now rewrite Mem|split].
- intros spec I;destruct(Fields spec I)as(h & q & P & G & Ready).
exists h,q;split;[unfold heap_ptr_at;rewrite Keys by discriminate;exact P|].
split;[unfold gas_cell;now rewrite Mem|exact(truncate_row_data s t h q Mem Dom Byte Ready)].
- exists hp,r;split;[unfold heap_ptr_at;rewrite Keys by discriminate;exact H|].
split;[split;[now rewrite Dom|unfold gas_cell;now rewrite Mem]|exact(conj(truncate_row_data s t hp r Mem Dom Byte R)W)].
Qed.

Lemma success_switch (en x:state 64 F) site args:
mapped en ->covered en ->caller_table_links en ->
lreach Qz34d.finish_body en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell mid kid 160=panSem.Word(n2w 0)) ->
caller_table_links mid /\covered mid) ->
caller_table_links x /\covered x.
Proof.
intros M C Links At Here Pre.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qzdf8.reached_byte_order _ _ _ _ Path)as Byte.
destruct(finish_incorporate_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(merge_creation_clean en x site args kid A At Here Arm). }
destruct(finish_incorporate_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
unfold gas_cell in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
destruct(Pre sn mid Lex E Ch Run Mem Clean)as(L & Cov).
assert(S:mapped sn)by(change(mapped(state_frame sn));now rewrite E).
pose proof(mapped_preserved _ _ _ _ Run S)as Y.
assert(B:be (set_var (strlit "empty") v ds)=be mid).
{ rewrite Byte,(Qzf02.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym E)). }
exact(conj(switch_caller mid (set_var (strlit "empty") v ds) Y X B Mem Keys L)(covered_switch dir tx lo owns mid (set_var (strlit "empty") v ds) Y X B Mem Keys Cov)).
- exact(conj(switch_caller en ds M X Byte Mem Keys Links)(covered_switch dir tx lo owns en ds M X Byte Mem Keys C)).
Qed.
End Switch.
End Qz3447.

Module Qz3448.
Import Qz31f.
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
Import Qz18a0 Qzd62 Qz455 Qz18f8 Qz1735 Qz191e Qz17 Qz50 Qz30fa Qz1a7e Qz30ef Qz5 Qz67b Qz162 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz30fd Qz3265 Qz13e7 Qz2ff Qz1a3 Qz100d Qz1ea0 Qz34d Qz44f Qz203b Qz2039 Qzdf8 Qzf02.
Import Qz3266 Qz1175 Qzdb Qze1d Qz1173 Qz1158.
Import Qz1cba Qz1b0a Qz1f52.
Import ListNotations.
Lemma switch_gap {F}(s t:state 64 F) msg frames:
mapped s ->mapped t ->be t=be s ->memory t=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
packet_cache_gap msg s frames ->packet_cache_gap msg t frames.
Proof.
intros M X Byte Mem Keys Gap w item Live p q In b len Alloc.
assert(Old:live_cache s w item).
{ destruct Live as(h & H & A & Cap & Low & Ready).
exists h;split;[unfold heap_ptr_at;rewrite <-Keys by discriminate;exact H|].
refine(conj A(conj Cap(conj Low(cache_regions_frame t s h h w item Ready (N.le_refl _) _
(eq_trans(proj2 M)(eq_sym(proj2 X))) (eq_sym Byte) _)))).
- symmetry;apply Keys;discriminate.
- intros;now rewrite Mem. }
refine(Gap w item Old p q In b len _).
unfold packet_allocations,relocated_segment,gas_cell in *;now rewrite Mem in Alloc.
Qed.

Import Qz3446.
Lemma success_packet_gap {F}(en x:state 64 F) site args rec parent msg:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell en rec 0=panSem.Word parent ->(forall prev,packet_cache_gap msg en [(parent,prev)]) ->
lreach Qz34d.finish_body en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell mid kid 160=panSem.Word(n2w 0)) ->
forall prev,packet_cache_gap msg mid [(parent,prev)]) ->
forall e,FLOOKUP(globals x)(strlit "ev")=Some(ValWord e) ->forall prev,packet_cache_gap msg x [(e,prev)].
Proof.
intros M Cur Slot Old At Here Pre e Active prev.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qzdf8.reached_byte_order _ _ _ _ Path)as Byte.
destruct(finish_incorporate_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & Switch & Keys & -> & _)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(merge_creation_clean en x site args kid A At Here Arm). }
destruct(finish_incorporate_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & Switch & Keys & -> & _).
change(FLOOKUP(globals ds)(strlit "ev")=Some(ValWord e))in Active.
rewrite (Switch rec parent Cur Slot)in Active;injection Active as <-.
unfold gas_cell in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
assert(S:mapped sn)by(change(mapped(state_frame sn));now rewrite E).
refine(switch_gap mid _ msg _ (mapped_preserved _ _ _ _ Run S) X _ Mem Keys (Pre sn mid Lex E Ch Run Mem Clean prev)).
rewrite Byte,(Qzf02.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym E)).
- rewrite (Switch rec parent Cur Slot)in Active;injection Active as <-.
exact(switch_gap en ds msg _ M X Byte Mem Keys (Old prev)).
Qed.
End Qz3448.

Module Qz3449.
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
Import Qzd6b Qz21c2 Qz2765 Qz2467 Qz2751 Qz2503 Qz1a59 Qz1a6b Qz2397 Qz2304 Qz1f55 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qz44f Qz34d Qz46 Qze5 Qzd8a Qz17 Qz7e Qz50 Qz51 Qz3249 Qz324b Qz3246 Qz3248 Qz2e8a Qz2e8c Qz1a74 Qz2ea8 Qz1b90 Qz1b0a Qzd6c Qz1a51 Qz5 Qz67b Qz2cd Qz2d4 Qz256b Qz162 Qzde9 Qz189c Qz4b.
Import Qz9ec Qz3057.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.

Import Qz3257 Qz3253.

Import Qz343d Qz343e Qz343f Qz323d Qz30fd Qz100d Qz2e8b Qz2466 Qzf0a Qz204d.

Import Qz3434 Qz2467.

Lemma successful_creation_return (en sn mid:T) child rec parent prev
bs pl rows n bo arr tx log buf dir floor msg fence first (owns:word 64->N->Prop):
finish_entry_facts en child rec parent prev ->
payment_finish_frames en bs tx msg fence first ->
creation_journal_bounds bs tx log bo arr floor ->
caller_table_links en ->child_message_links en child msg ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first en ->
runtime_tables_owning en bs tx msg fence first owns ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid child 160=panSem.Word(n2w 0) ->
exists message,returned_deposit en en mid child message /\
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target).
Proof.
intros Facts (ev & slot & p & Ev & Slot & _ & _ & _ & kind & pm & Tag & Field & Target)
Bounds Links Child Seed Tables Sizes Read Lex Eq K Ch Run Clean.
destruct Facts as(_ & _ & _ & empty & _ & _ & _ & _ & _ & M & A & Cur & _ & _ & Fr &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _).
unfold active_child in Ev;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Slot;injection Slot as <-.
destruct(creation_record_locals en sn rec kind pm Cur Tag Field Lex)as(Kind & Msg).
unfold has_word in Kind;rewrite K in Kind;injection Kind as <-.
destruct(classic(gas_cell sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
2:{ exfalso;exact(proj1(failed_creation_covered en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Bounds Links Child Fr Seed Sizes Read Eq K Ch Dirty Run)Clean). }
destruct(deposit_frames _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) (proj1 M) K Ch Msg Zero Run)
as(d & done & Site & C & N & Same & [(rv & Exec & End)|(err & h & final & Exec & _ & Err & H & Handler & End)]).
- assert(Z:gas_cell en child 160=panSem.Word(n2w 0))by(exact(eq_trans (f_equal(fun a=>gas_cell a child 160)(eq_sym Eq)) Zero)).
exists pm;split;[|exact(Target eq_refl Z)].
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exfalso;exact(proj1(caught_creation_covered en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Fr A Empty Links Bounds Child Seed Tables Read Eq Run (eq_trans Same Eq) Exec H Err Handler End)Clean).
Qed.
End Qz3449.

Module Qz344a.
Import Qz3256.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz1 Qz18f8 Qzd68 Qz1853 Qz17 Qz2ff Qz1e8b Qz67e Qz7e Qz9ff Qz3255 Qz1a74 Qz3250 Qz2d89 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qzde9 Qz889 Qz189c.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate guest_table guestAst.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\caller_table_links s).

Lemma ordinary_code_updates_low:
mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->w2n msg+176<=w2n packet ->
forall b l,owns b l ->w2n watch+8<=w2n bs ->contained_word b l watch ->
history_code_accounts root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
history_hashed_sites root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At (key & Address & OwnedKey) Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=add_interval owns hash top).
set(reg:=fun st:state 64 F=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x /\caller_table_links x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:has_word site(strlit "addr")key)by(unfold has_word;rewrite Addr;exact Address).
refine(proj2(placed_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj (conj Init Links) eq_refl))).
- intros x y E ((R & W) & Prev);split;[|now rewrite (f_equal memory E:memory y=memory x)];split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W).
- intros x ((((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys ((R & W) & Prev);split.
2:{ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as <-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(payment_runtime_frame x y bs tx msg fence first wide hp next (proj1 R) Frame W).
- intros x out v tab desc Visit Tab Key Val Slot ((R & Prev) & Word0) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
destruct(payment_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) Q Tab Key Val R Run Prev)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch (or_introl Owned0) Cell);[exact Word0|destruct Geo as(BL & _);lia].
- intros body x out v Kind Visit K (R & Word0) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide (fun b n O=>or_introl O) body x out v key Kind
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia))as(New & Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Updates.
End Qz344a.

Module Qz344b.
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
Import Qzd6b Qzdf9 Qz18a0 Qz1502 Qzd62 Qzdb Qz3 Qz17a7 Qz18f8 Qzd68 Qz17e Qz46 Qz17 Qz2d82 Qz2ff Qz9ff Qz50 Qz1a74 Qz324d Qz1a73 Qz324e Qz18a4 Qz2d85 Qz18a9 Qz2d86 Qz67b Qz9ec Qz6b0 Qz162 Qzde9 Qz889 Qz18f4 Qz189c.
Import Qz1e71 Qz1ea6 Qzf0b Qz18bb Qz4b.
Open Scope N_scope.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Local Abbreviation mark:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem ordinary_clear_low {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
let key:=block_key_address bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
forall watch,w2n watch+8<=w2n bs ->
(exists region size,owns region size /\contained_word region size watch) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->(reg t /\caller_table_links t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room (J & Cap) Geo Buf End watch Below (region & size & Held & Piece) Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qzdf9.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).

set(P:=fun s:state 64 F=>reg s /\caller_table_links s /\gas_cell s tx 32=gas_cell en tx 32 /\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0 & B0 & _ & C0);exact(conj(conj A0 B0)C0)).
refine(observed_destroy_return en t P ret Map Run _ _ _ (conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E (R & W & Cell & Kept);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(caller_table_links_frame s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte (R & W & Cell & Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W)|unfold gas_cell;rewrite Mem;auto].
- intros b u v value Kind At Eval (R & W & Cell & Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
pose proof(runtime_tables_with_packet u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction u bs tx msg fence first owns base Base (proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+ destruct(registered_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|split;[exact(payment_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ now rewrite(Cells region size watch Held Piece). }
unfold gas_cell;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold contained_word;lia].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(storage_key_range u v key value (proj1 Mu) KeyName ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(registered_key_scratch_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52))) Low ltac:(lia) OwnKey G D B Cells).
* split.
{ pose proof(proj1 R)as(hp & o & f & w & H & _).
assert(Next:heap_ptr_at v hp)by(unfold heap_ptr_at;now rewrite G).
refine(payment_links_window u v bs tx msg fence first hp hp owns key 64 0 (proj1 R) H Next (N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey) _ _ D B (N.le_0_l _) (or_introl eq_refl) _ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|left;lia]].
unfold gas_cell;rewrite Cells;[exact Cell|right;lia].
+ destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:gas_cell u tx 32=Word tab)by(now rewrite Cell).
assert(Names:creation_journal_names u log)by(split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(payment_mutable_jdel u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto) ltac:(vm_compute;intuition discriminate) Field
Tab Arg R Eval W)as(Rt & L & Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ rewrite(Cells region size watch Held Piece);[exact Kept|lia]. }
unfold gas_cell;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold contained_word;lia|lia].
Qed.
End Qz344b.

Module Qz344c.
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
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz18f1 Qz18f2 Qz1 Qz18f8 Qzd68 Qz17 Qz2ff Qz67e Qz7e Qz9ff Qz1a74 Qz3250 Qz18a4 Qz18a9 Qz2c97 Qz1e72 Qz162 Qzde9 Qz889 Qz18f4 Qz189c.
Import Qz67b Qz50.
Import Qz1e71 Qz1ea6 Qzf0b Qz18bb Qz4b.
Open Scope N_scope.

Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem ordinary_commit_low {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
forall watch,w2n watch+8<=w2n bs ->
(exists region size,owns region size /\contained_word region size watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->caller_table_links u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v /\caller_table_links v) /\memory v watch=memory u watch) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->(reg t /\caller_table_links t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room (J & Cap) Geo watch Below (region & size & Held & Piece) Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s /\caller_table_links s) /\memory s watch=memory en watch).
refine(observed_commit_return en t P ret Map Run _ _ _ (conj (conj Init Links) eq_refl)).
- intros s z E ((R & W) & Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s z E W).
- intros s z Ms Data Dom Byte ((R & W) & Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W).
- intros b u v value Kind At Eval ((R & W) & Kept).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(runtime_tables_with_packet u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction u bs tx msg fence first owns base Base (proj1 R)))as Layout.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key At)as Ku.
change(has_word u(strlit "key")key)in Ku.
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code At)as Bind.
assert(Names:creation_journal_names u log).
{ split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(payment_mutable_jset u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns commit_account_spec tab key val value
(path_mapped _ _ _ _ Map At) Base Names Geo ltac:(unfold tx_rows,commit_account_spec;cbn[List.In];tauto)
ltac:(unfold commit_account_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(Above & _);lia].
+ destruct(Clear u v value At R W Eval ltac:(lia))as(New & Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End Qz344c.

Module Qz344d.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18d1 Qzd6b Qzd62 Qz1 Qz2d7d Qz18ed Qzd68 Qz436 Qz22 Qz17 Qz2ff Qz60f Qz67e Qz19d Qz7e Qz30d3 Qz18e7 Qz18a4 Qz2d7e Qz1a3 Qz5 Qz67b Qz1d Qz18d0 Qz1830 Qzd0d Qzd19.
Import Qzde9 Qz162 Qz4b.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Section ReadLinks.
Variable deploy:prog 64.

Theorem ordinary_read_low (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz1d.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
(forall a,watch a ->w2n sponge_frontier<=w2n a /\input_nibble_order start a) ->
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
intros a W;destruct(Bounds a W)as(L & Order).
destruct(under_output_nibble input ctxt s0 k _ en child x a D Origin At Order)as(nib2 & Key2 & Gap2).
rewrite Bound in Key2;injection Key2 as <-.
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
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0117.Qz2d7e.pre_getter_checked])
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
End Qz344d.

Module Qz344e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qz3 Qz1 Qzd68 Qz1853 Qz436 Qz17 Qz4d0 Qz2ff Qz1e8d Qz7e Qz9ff Qz1e8e Qz1a73 Qz18a4 Qz18a9 Qz2d7b Qz18bb Qz2d7f Qz1a3 Qz1e86 Qz1d Qz162 Qz189c Qz4b.
Import Qz67e.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition payment_hashed_sites:=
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
reg fin(add_interval owns hp top) /\caller_table_links fin.

Theorem payment_hash_publication start:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
payment_hashed_sites ->
forall call fin ptr len value,reached root entry (function_body guestFn_set_code)call ->
(exists key,has_word call(strlit "addr")key /\owned_query 20 owns key) ->
has_word call(strlit "code")ptr ->has_word call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns /\caller_table_links call ->reg fin owns /\caller_table_links fin.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut (Init & Links).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & Fm & Mf & TopFit & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(placed_code_hash call fin hp len _ _ _ value Mc Ptr Max Len (reached_set_code_workspace start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=heap_next hp(n2w 32))in *.
assert(Group:reg site(add_interval owns hp top)).
{ refine(reserve_hashed_buffer call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n sponge_frontier) Mc Init Prefix Ptr H (aligned_heap_next _ _) ltac:(lia) Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:caller_table_links site).
{ refine(payment_links_window call site bs tx msg fence first hp top owns hp 0 (w2n sponge_frontier)
(proj1 Init) Ptr H ltac:(lia) ltac:(left;lia) (or_intror eq_refl) _ _ Dom Byte Bfloor (or_intror Prefix) _ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Low High _;exact(Mem a Low High). }
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold has_word;rewrite Names by discriminate;exact Code) Size (Names (strlit "addr") ltac:(discriminate) ltac:(discriminate))
Small Range (proj1 Room) H Exec Cut' Group L)as((Gr & Cat) & Keep).
split.
- refine(registered_message_frame last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last (conj _ Cat)).
exact(runtime_table_restriction last bs tx msg fence first _ owns (fun b n R=>or_introl R) Gr).
- exact(caller_table_links_frame last fin Last Keep).
Qed.
End Hash.
End Qz344e.

Module Qz344f.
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
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz18f1 Qz18f2 Qz1 Qz18f8 Qzd68 Qz17 Qz2ff Qz67e Qz7e Qz9ff Qz1a74 Qz3250 Qz18a4 Qz18a9 Qz2c97 Qz1e72 Qz162 Qzde9 Qz889 Qz18f4 Qz189c.
Open Scope N_scope.

Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem payment_mutable_commit {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
(forall u v value,reached commit en clear_storage u ->reg u ->caller_table_links u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
reg v /\caller_table_links v) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros base reg Map Key Q Base Room (J & Cap) Geo Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>reg s /\caller_table_links s).
refine(observed_commit_return en t P ret Map Run _ _ _ (conj Init Links)).
- intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s z E W).
- intros s z Ms Data Dom Byte (R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W).
- intros b u v value Kind At Eval (R & W).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key At)as Ku.
change(has_word u(strlit "key")key)in Ku.
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code At)as Bind.
assert(Names:creation_journal_names u log).
{ split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(payment_mutable_jset u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns commit_account_spec tab key val value
(path_mapped _ _ _ _ Map At) Base Names Geo ltac:(unfold tx_rows,commit_account_spec;cbn[List.In];tauto)
ltac:(unfold commit_account_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
exact(conj Rt L).
+ exact(Clear u v value At R W Eval ltac:(lia)).
Qed.
End Qz344f.

Module Qz3450.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18d1 Qzd6b Qzd62 Qz1 Qz2d7d Qz18ed Qzd68 Qz436 Qz22 Qz17 Qz2ff Qz60f Qz67e Qz19d Qz7e Qz30d3 Qz18e7 Qz18a4 Qz2d7e Qz1a3 Qz5 Qz67b Qz1d Qz18d0 Qz1830 Qzd0d Qzd19.
Import Qzde9 Qz162 Qz4b.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Section ReadLinks.
Variable deploy:prog 64.

Theorem history_heap_read_words (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz1d.entry_call start deploy en ->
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
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0117.Qz2d7e.pre_getter_checked])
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
End Qz3450.

Module Qz3451.
Import Qz344b Qz344c Qz344d.
Import Qz30d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz1 Qz18f8 Qzd68 Qz1853 Qz436 Qz22 Qz17 Qz4d0 Qz2ff Qz60f Qz1e8b Qz67e Qz7e Qz9ff Qz30d5 Qz30d6 Qz344e Qz1a74 Qz3250 Qz2d89 Qz18a4 Qz18a9 Qz2d7b Qz18be Qz2d7e Qz1a3 Qz1e86 Qz1d Qz162 Qz889 Qz1830 Qz189c Qz4b.
Import Qz1e2a Qz344f Qz335b Qz9ec.
Import Qz156a.
Open Scope N_scope.

Import alignment.
Import Qz46 Qzdb.

Import Qz324f Qz3251 Qz3256 Qz3450 Qz67b Qz5.
Local Opaque evaluate guest_table guestAst.

Theorem ordinary_accounts_low input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached Qz1d.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall region size watch,owns region size ->contained_word region size watch ->
w2n watch+8<=w2n bs ->w2n sponge_frontier<=w2n watch ->input_nibble_order start watch ->
history_code_accounts root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low Early Order.
intros wide More body x out v key Kind Get Name Query (R & Prev) Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
refine(ordinary_commit_low x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To) Name Query Sub Room Names Geo watch Low (ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell))) _ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0 & Out & Sub0).
destruct(output_storage_key_binding input ctxt s0 k out0 _ u D Out (reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached root entry _ u log (proj1 M) Stable AtU J)as Ju.
exact(ordinary_clear_low u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU) Sub Room Ju Geo Buf0 KeyEnd watch Low (ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell))) Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:under_output start (function_body guestFn_get_account)x).
{ destruct Packet as(out0 & Out & Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia) Room Sub (ex_intro _ key(conj Name Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) x lower bs tx msg fence first wide key (path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R Prev).
- pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & TF & FM & _).
destruct(ordinary_read_low _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v (fun a=>a=watch)
D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub (ex_intro _ key(conj Name Query))
ltac:(intros q ->;exact(conj Early Order)) ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell]) R)as(_ & Keep).
exact(Keep watch eq_refl).
Qed.
End Qz3451.

Module Qz3452.
Import Qz30d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz1 Qz18f8 Qzd68 Qz1853 Qz436 Qz22 Qz17 Qz4d0 Qz2ff Qz60f Qz1e8b Qz67e Qz7e Qz9ff Qz30d5 Qz30d6 Qz344e Qz1a74 Qz3250 Qz2d89 Qz18a4 Qz18a9 Qz2d7b Qz18be Qz2d7e Qz1a3 Qz1e86 Qz1d Qz162 Qz889 Qz1830 Qz189c Qz4b.
Import Qz1e2a Qz344f Qz335b Qz9ec.
Import Qz156a.
Open Scope N_scope.

Import alignment.
Import Qz46 Qzdb.

Lemma payment_deposit_target {F}(entry call:state 64 F) msg ptr (watch:word 64->Prop) (owns:word 64->N->Prop):
watch(msg+n2w 32)%w ->(exists key,gas_cell entry msg 32=Word key /\owned_query 20 owns key) ->
creation_deposit_origin entry msg watch call ptr ->exists key,has_word call(strlit "addr")key /\owned_query 20 owns key.
Proof.
intros WatchMsg (key & AtEntry & OwnedKey) Origin;exists key;split;[|exact OwnedKey].
destruct Origin as(finish & install & last & rv & _ & _ & _ & _ & _ & (m & k0 & AtInstall & Address & Field) & Message & FloorMsg & Keep).
unfold has_word in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as <-.
specialize(Field ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt ptr);lia);lia)).
unfold gas_cell in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as <-;exact Address.
Qed.

Theorem payment_code_updates input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached Qz1d.entry_call start root entry ->w2n msg+176<=w2n packet ->
payment_hashed_sites root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room.
intros call site fin hash ptr len value At (key & Address & OwnedKey) Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(wide:=add_interval owns hash top).
set(bytes:=w2n stop-w2n packet).
set(reg:=fun st:state 64 HostMemory.HostMemory=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(Good:=fun x=>reg x /\caller_table_links x).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:has_word site(strlit "addr")key)by(unfold has_word;rewrite Addr;exact Address).
refine(placed_code_updates site Good tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj Init Links)).
- intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W).
- intros x (((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys (R & W);split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(payment_runtime_frame x y bs tx msg fence first wide hp next (proj1 R) Frame W).
- intros x out v tab desc Visit Tab Key Val Slot (R & Prev) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
destruct(payment_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) Q Tab Key Val R Run Prev)as(Rt & L & Cells).
exact(conj Rt L).
- intros body x out v Kind Visit K (R & Prev) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct Kind as[->| ->].
2:{ pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
refine(payment_mutable_commit x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To) Name Query (fun b n B=>or_introl(Base b n B)) Room Names Geo _ R Run ltac:(lia) Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0 & Out & Sub0).
destruct(output_storage_key_binding input ctxt s0 k out0 _ u D Out (reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached root entry _ u log (proj1 M) Stable AtU J)as Ju.
exact(payment_destroy_storage u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B)) Room Ju Geo Buf0 KeyEnd Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as Get.
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:under_output start (function_body guestFn_get_account)x).
{ destruct Packet as(out0 & Out & Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
assert(Sub:forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->wide b n)
by(intros b n B;left;exact(Base _ _ B)).
exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia) Room Sub (ex_intro _ key(conj Name Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) x lower bs tx msg fence first wide key (path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R Prev).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Qz3452.

Module Qz3453.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qz1bf9 Qz18f8 Qz437 Qzd68 Qz436 Qz22 Qz17 Qz60f Qz67e Qz7e Qz2e8a Qz3452 Qz344e Qz30d3 Qz18bb Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Theorem payment_code_publications input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->
journal_code root ->under_output start root en ->
reached Qz1d.entry_call start root en ->w2n msg+176<=w2n packet ->
payment_publications en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected root.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Bounds Names Stable Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
intros x fin hp len v Path (key & region & Address & Tgt & Size & Cover) Code Len Small Range Exec Cut ((Rx & Catalog) & Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(combine_runtime_regions x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
pose proof(payment_code_updates input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Broad KeyEnd Bounds Names Stable Origin Root Room)as Hashed.
destruct(payment_hash_publication root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start M (Qz437.declaration_base _ _ _ D) Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) Hashed
x fin hp len v Path (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables Catalog)Prev))as((Rt & Ct) & Lt).
exact(conj(conj(runtime_table_restriction fin bs tx msg fence first wide protected Sub Rt)Ct)Lt).
Qed.
End Qz3453.

Module Qz3454.
Import Qz30d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz1 Qz18f8 Qzd68 Qz1853 Qz436 Qz22 Qz17 Qz4d0 Qz2ff Qz60f Qz1e8b Qz67e Qz7e Qz9ff Qz30d5 Qz30d6 Qz344e Qz1a74 Qz3250 Qz2d89 Qz18a4 Qz18a9 Qz2d7b Qz18be Qz2d7e Qz1a3 Qz1e86 Qz1d Qz162 Qz889 Qz1830 Qz189c Qz4b.
Import Qz1e2a Qz344f Qz335b Qz9ec.
Import Qz156a.
Open Scope N_scope.

Import alignment.
Import Qz46 Qzdb.

Import Qz324f Qz3251 Qz3256 Qz3450 Qz67b Qz5.
Local Opaque evaluate guest_table guestAst.

Theorem history_update_accounts input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached Qz1d.entry_call start root entry ->w2n msg+176<=w2n packet ->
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
End Qz3454.

Module Qz3455.
Import Qz21b1.
Import Qz13e7 Qz14e7.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.

Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Import Qz3268 Qz3265.
Import Qz1ccc Qz333d Qzd62 Qzd6b Qz16f4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz9fd Qz15ba Qz1cba Qz1eef Qz329b Qz3385 Qz20dc Qz1f40 Qz12ff Qz32c5 Qzc31.
Import Parameters.


Import Qz3443 Qz2c92 Qz1a59 Qz18bb.
Import Qz1914.

Import Qzc2d Qz12f9.
(* A preserving writer may change the heap pointer. The protected order
   array itself bounds the table at the new pointer. *)
Lemma cache_after_reserved_writes (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet:
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
preserves_reservations s t bs tx msg fence first ->
(forall more,runtime_tables_owning s bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->contained_word b l watch ->
memory t watch=memory s watch) ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory t a=memory s a) ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Dom Byte W Frame Upper Below
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & Low & Old).
pose proof Old as(Name & (_ & Slot) & _ & Fit & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
specialize(Below world Name Work).
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply Below;lia. }
assert(New:live_cache t world item).
{ destruct(Frame _ Group)as(top & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Bound:w2n(array_order(table_arrays_at item))+(array_capacity(table_arrays_at item)+1)*8<=w2n top).
{ refine(proj2(proj2(Bounds (array_order(table_arrays_at item)) ((array_capacity(table_arrays_at item)+1)*8) _))).
right;right;right;right;right;auto. }
assert(R:witness_storage_cache s top world item).
{ destruct Old as(Nm & Slot0 & Size & Older & Base & Width & Wide & Half & Ak & An & Ao & _ & Shape).
exact(conj Nm(conj Slot0(conj Size(conj Older(conj Base(conj Width(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj Bound Shape)))))))))))). }
exists top;refine(conj H(conj Al(conj Max(conj Low
(cache_regions_frame s t top top world item R (N.le_refl _) W Dom Byte _))))).
intros b len a Reg C.
destruct Reg as[(-> & ->)|Seg].
- apply Below;unfold contained_word in C;lia.
- destruct(Gap b len Seg)as[Early|Late].
+ pose proof(instance_span s h item b len Ready Seg).
apply Below;unfold contained_word in C;lia.
+ exact(Upper _ Group b len a (or_intror(or_intror Seg)) Late C). }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz3455.

Module Qz3456.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qz1bf9 Qz18f8 Qz437 Qzd68 Qz436 Qz22 Qz17 Qz60f Qz67e Qz7e Qz2e8a Qz3452 Qz344e Qz30d3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz3453 Qz3454 Qz3256 Qz3255 Qz3254 Qz18a4 Qzf0b Qz67b Qz1 Qz1a59 Qz18bb.
Import Qz3 Qz189c.
Import Qz162 Qz4b Qz2ff.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Theorem history_publication_heap input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->
journal_code root ->under_output start root en ->
reached Qz1d.entry_call start root en ->w2n msg+176<=w2n packet ->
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
M (Qz437.declaration_base _ _ _ D) Root ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(destruct Cell;lia) (ex_intro _ b(ex_intro _ l(conj(or_intror O)Cell))) Sub _
x y hp len rv At Target Code Len Small Range Exec Cut (conj(conj Tables Catalog)Prev)).
intros expanded Next.
refine(history_code_updates root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded watch
Me (fun q size H=>Next q size(Sub q size H)) Geo Names Stable Room b l (Next _ _ (or_intror O)) Low Cell _).
exact(history_update_accounts input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded
D U P Nib Sponge Bl Arr Floor (fun q size H=>Next q size(Sub q size H)) KeyEnd Geo Names Stable Origin Root Room
b l watch (Next _ _ (or_intror O)) Cell Low).
Qed.
End Qz3456.

Module Qz3457.
Import Qz344a Qz3451 Qz3386 Qz1cb6.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qz1bf9 Qz18f8 Qz437 Qzd68 Qz436 Qz22 Qz17 Qz60f Qz67e Qz7e Qz2e8a Qz3452 Qz344e Qz30d3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz3453 Qz3454 Qz3256 Qz3255 Qz3254 Qz18a4 Qzf0b Qz67b Qz1 Qz1a59 Qz18bb.
Import Qz3 Qz189c.
Import Qz162 Qz4b Qz2ff.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz3455 Qz3437 Qz3388 Qz3456 Qz1cb6 Qz12f9 Qz2f5 Qz1a3 Qz50.
Import finite_map.
Import HostMemory.

Import Qz3257 Qz34d Qz12f9 Qz189c.
Definition ordinary_setter_low (start:state 64 HostMemory.HostMemory) (bs:word 64) (x y:state 64 HostMemory.HostMemory):=
caller_table_links y /\
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\
(forall world,witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory y a=memory x a).

Theorem ordinary_setter_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->

under_output start Qz34d.finish_body en ->
reached Qz1d.entry_call start Qz34d.finish_body en ->w2n msg+176<=w2n packet ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected en lower
(ordinary_setter_low start bs).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (Reg & Links).
assert(J:journal_code Qz34d.finish_body)by(split;reflexivity).
pose proof(payment_code_publications input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (conj Reg Links))as(_ & New).
split;[exact New|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
split;[exact(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)|].
intros world (Front & _ & _ & nib & K & Bound) a Lo Hi.
assert(Order:input_nibble_order start a).
{ intros q Q;rewrite K in Q;injection Q as <-;lia. }
destruct Target as(key & region & Address & Tgt & Size & Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(combine_runtime_regions x bs tx msg fence first protected region (proj1 Reg) Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide (n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:contained_word (n2w 88)(w2n bs+80-88) a).
{ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(history_hash_word _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start a M (declaration_base _ _ _ D) Root Prefix
(Base _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
(ex_intro _ _ (ex_intro _ _ (conj Prefix Cell))) _
x y hp len rv At (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables (proj2 Reg))Links)).
refine(ordinary_code_updates_low _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a
(path_mapped _ _ _ _ M Root) Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(ordinary_accounts_low input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia) Order).
Qed.
End Qz3457.

Module Qz3458.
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
Import Qzd6b Qz21c2 Qz2765 Qz2467 Qz2751 Qz2503 Qz1a59 Qz1a6b Qz2397 Qz2304 Qz1f55 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qz44f Qz34d Qz46 Qze5 Qzd8a Qz17 Qz7e Qz50 Qz51 Qz3249 Qz324b Qz3246 Qz3248 Qz2e8a Qz2e8c Qz1a74 Qz2ea8 Qz1b90 Qz1b0a Qzd6c Qz1a51 Qz5 Qz67b Qz2cd Qz2d4 Qz256b Qz162 Qzde9 Qz189c Qz4b.
Import Qz9ec Qz3057.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.

Import Qz3257 Qz3253.
Import Qz3457 Qz12f9 Qz3057.
Lemma normal_creation_words (start en mid last:T) child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
evaluate(Qz34d.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
caller_table_links mid /\
(forall world,witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory mid a=memory en a) /\
(forall b len,owns b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->
forall a,contained_word b len a ->memory mid a=memory en a) /\
(forall a,w2n child+280<=w2n a ->memory mid a=memory en a).
Proof.
intros M A Fr (fp & top & Fp & Sp & Le & Top) Links Owned Room Reg Publish Upper LowKeep Run Time Ret (target & Read & Above0 & Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp & os & fs & ws0 & H & Al & Cap & _).
destruct(returned_setter_credit en en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Debit & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
assert(Tgt:payment_code_target bs tx msg fence first x).
{ rewrite (Msg Above0),Read in Cell;injection Cell as ->.

destruct(payment_reserved_query en bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_return_time _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
pose proof(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links)as Lx.
destruct(LowKeep x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(Ly & _ & Low).
destruct(Upper x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(_ & Above).
pose proof R as(h0 & _ & _ & _ & H0 & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
split;[exact(caller_table_links_data y mid MG D B Ly)|].
split.
- intros world Space a Lo Hi;rewrite(f_equal fst MG:memory mid=memory y), (Low world Space a Lo Hi).
exact(table_older_words _ _ _ _ Step a ltac:(lia)).
- split.
+ intros b k O Early End a Fit;rewrite(f_equal fst MG:memory mid=memory y), (Above owns (proj1 Rx) b k a O Early Fit).
unfold contained_word in Fit;exact(table_older_words _ _ _ _ Step a ltac:(lia)).
+ intros a AboveChild.
pose proof(proj1 Fr)as Base.
assert(Order:history_order x a).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|lia]. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx) a ltac:(lia) Order)as(_ & Keep).
rewrite(f_equal fst MG:memory mid=memory y),Keep.
apply W;[lia|].
intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia.
Qed.
End Qz3458.

Module Qz3459.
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
Import Qzd6b Qz21c2 Qz2765 Qz2467 Qz2751 Qz2503 Qz1a59 Qz1a6b Qz2397 Qz2304 Qz1f55 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qz44f Qz34d Qz46 Qze5 Qzd8a Qz17 Qz7e Qz50 Qz51 Qz3249 Qz324b Qz3246 Qz3248 Qz2e8a Qz2e8c Qz1a74 Qz2ea8 Qz1b90 Qz1b0a Qzd6c Qz1a51 Qz5 Qz67b Qz2cd Qz2d4 Qz256b Qz162 Qzde9 Qz189c Qz4b.
Import Qz9ec Qz3057.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.

Import Qz3257 Qz3253.
Import Qz3457 Qz12f9 Qz3057.
Import Qz3458 Qz3069 Qz30fd Qz3265 Qz25ce Qz1cba Qz3385 Qz30ef Qz1f40 Qz1cb6 Qz13e7 ProtectedGlobal Qz2f5 Qz44f Qz13e5.
Lemma returned_merge_inputs (start en sn mid last:T) parent child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
evaluate(Qz34d.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
process_cache_exit start en bs arr tx msg fence first packet ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
(forall t:T,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,live_cache t w q ->live_cache en w q) ->
forall previous,packet_cache_gap msg t [(parent,previous)]) ->
(forall previous,packet_cache_gap msg mid [(parent,previous)]) /\
caller_table_links mid /\covered_reads dir (w2n arr+128) (w2n tx) owns mid.
Proof.
intros M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target Eq Exec Exit Read Gap.
destruct(normal_creation_words start en mid last child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target)as(Caller & Below & Band & High).
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Gl:globals sn=globals en)by exact(f_equal (@globals _ _) Eq).
split.
- refine(Gap mid High _).
intros other row Curr.
destruct Exit as(w & item & region & bytes & _ & _ & _ & _ & Space & Place & Cache & _).
pose proof Cache as(_ & _ & _ & _ & _ & Key & (_ & Slot) & _ & RoomW & _).
pose proof Curr as(_ & _ & _ & _ & _ & Key0 & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(creation_finish_prefix,sn)(proj1 Ms) eq_refl _ _ Exec)as Ws.
change(FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals sn)(strlit "ws"))in Ws.
rewrite Ws,Gl,Key in Key0;injection Key0 as <-.
assert(Same:item=row).
{ apply(descriptor_same en mid w item row Cache Curr).
destruct Place as(lo & hi & Min & tab & _ & _ & _ & _ & EqTab & Limit & _).
unfold gas_cell in Slot;rewrite EqTab in Slot;injection Slot as ->.
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
gas_cell mid b i=gas_cell en b i).
{ intros b i L U;unfold gas_cell;apply(Below w Space);
rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i & I & Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst row;exact Cache.
- split;[exact Caller|].
destruct(deposit_prefix_growth en sn mid M Eq Exec)as(Dom & Grow).
destruct(evaluate_invariants _ _ _ _ Exec)as(_ & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) owns en mid M Read _ Dom (eq_trans Byte(f_equal (@be _ _)Eq)) _ _ Band).
+ intros h H;destruct(proj1 Reg)as(h0 & _ & _ & _ & P & _ & Max & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Grow (w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Ptr & G & _).
exists top;auto.
+ rewrite <-Gl;refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Exec);vm_compute;reflexivity.
+ rewrite <-Gl;refine(run_keeps_key (builder_index_name false) after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Exec);vm_compute;reflexivity.
Qed.
End Qz3459.

Module Qz345a.
Import Qz3434 Qz1c2a Qz323d.
Import Qz30fd Qz3266 Qz326f Qz2039 Qzdf8 Qzf02.
Import Qz343c.
Import Qz18a0 Qz189c.
Import Qzfd0.
Import Qz3437 Qz2e8b.
Import Qzf3e Qz17bb Qz1a2.
Import Qz3431 Qz18f8 Qzd62 Qzd6b Qzd68.
Import Qz3438 Qz3439 Qz326c Qzf0a Qz19a2 Qz2b72 Qz12c7.
Import Qz1f55 Qzf43 Qz1c6 Qz51.
Import Qzed7 Qz31f Qz45f Qzed4 Qz1960 Qz945.
Import Qz195b Qz17b9 Qz1c2b Qz1ea0 Qz100d Qz2020 Qz30df Qz30dd Qz1b3f Qz202b Qz30de Qz1709 Qz1964.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz326a Qz326b Qz204d Qz201a Qz201d Qz1c51 Qz195c Qz288c Qzf4e Qz2ff9 Qz4ac Qz60f Qz4b Qz22 Qzedb.
Local Opaque guestAst.
Import Qz343b Qz343a Qz3388 Qz1211.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3440 Qz3257.
Import Qz3445 Qz3240 Qz30ef Qzd62 Qzd6b Qz9ec.
Import Qz3447.
Import Qz3241.
Import Qz3448.
Import Qz3449 Qz2467 Qz2e8b Qz256b.
Import Qz3459 Qz3457 Qz3385 Qz1cba.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_rows_at_entry en child rec parent prev result last:
evaluate(Qz34d.finish_body,en)=(result,last) ->lower+1<=clock last ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first en ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
finish_entry_facts en child rec parent prev ->
payment_finish_frames en bs tx msg fence first ->history_order en child ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
caller_table_links en ->
child_message_links en child msg ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower ->
(forall t:S,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,live_cache t w q ->live_cache en w q) ->
forall previous,packet_cache_gap msg t [(parent,previous)]) ->
process_cache_exit start en bs arr tx msg fence first packet ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
(forall site x args ls,lreach Qz34d.finish_body en site x ->calls_here site(strlit "state_restore")args ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first (set_locals ls(dec_clock x))) ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns (fun _=>True) en.
Proof.
intros Body Time Covered Bounds Seed Sizes Facts Frames Order Owned Room Reg Publish Cover KeyGap Links Child Packed Through Exit Heap LowKeep Replay
site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
{ apply bool_decide_spec in Roll;subst f.
intros Changed Live.
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & Active & _).
pose proof(lreach_reached _ _ _ _ Lex)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qzdf8.reached_byte_order _ _ _ _ Path)as Byte.
assert(Site:covered_reads dir (w2n arr+128) (w2n tx) owns x /\child_message_links x child msg).
{ destruct(finish_rollback_message_reach en x site args Lex Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
2:{ exact(conj(covered_switch dir tx _ owns en ds M X Byte Mem Keys Covered)
(child_message_links_frame en ds child msg Mem Child)). }
pose proof(rollback_creation_failed en x site args child Active Lex Here Arm)as Fail.
destruct(finish_rollback_creation en x site args Lex Here Arm)as(sn & mid & ds & v & At & Eq & Ch & Run & _ & Mem & _ & Keys & -> & _).
assert(Failed:gas_cell mid child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite <-Mem;exact Fail. }
assert(After:covered_reads dir (w2n arr+128) (w2n tx) owns mid /\child_message_links mid child msg).
{ destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(skip_branch sn mid value Kind0 ltac:(congruence) Run).
- rewrite (proj1 Qz1c2a.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;exact(conj(covered_same _ _ _ _ en sn Eq Covered)
(child_message_links_frame en sn child msg (f_equal memory Eq) Child)). }
destruct(classic(gas_cell sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
- exact(clean_creation_covered en sn mid last child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Facts Frames Order Bounds Links Child Seed Owned Room Reg Covered Publish Body ltac:(lia) At Eq K Zero (eq_trans Ch Active) Run Failed).
- pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
exact(proj2(failed_creation_covered en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Bounds Links Child Fr Seed Sizes Covered Eq K (eq_trans Ch Active) Dirty Run)). }
destruct After as(C & L).
split;[|exact(child_message_links_frame mid _ child msg Mem L)].
assert(Sn:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
refine(covered_switch dir tx _ owns mid _ (mapped_preserved _ _ _ _ Run Sn) X _ Mem Keys C).
rewrite Byte,(Qzf02.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym Eq)). }
split;[exact(covered_same _ _ _ _ x call eq_refl (proj1 Site))|].
intros kid A;unfold active_child in A;rewrite Active in A;injection A as <-.
exact(proj2 Site). }
destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
{ apply bool_decide_spec in Merge;intros e Act Fr Pop Live.
pose proof(Through en (fun _ _=>eq_refl) (fun _ _ L=>L))as EntryGap.
subst f;pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & Active & Cur & _ & ReadParent & _).
assert(Prefix:forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell mid kid 160=panSem.Word(n2w 0)) ->
(forall previous,packet_cache_gap msg mid [(parent,previous)]) /\
caller_table_links mid /\covered_reads dir (w2n arr+128) (w2n tx) owns mid).
{ intros sn mid Path Eq Ch Run Mem Clean.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(skip_branch sn mid value Kind0 ltac:(congruence) Run).
- rewrite (proj1 Qz1c2a.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;split;[|exact(conj(caller_table_links_frame en sn Eq Links)(covered_same _ _ _ _ en sn Eq Covered))].
intro prev0;change(packet_cache_gap msg (state_frame sn) [(parent,prev0)]);rewrite Eq;apply EntryGap. }
destruct(successful_creation_return en sn mid child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first owns
Facts Frames Bounds Links Child Seed (proj1 Reg) Sizes Covered Path Eq K (eq_trans Ch Active) Run (Clean child Active))
as(message & Ret & Target).
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fc & _).
exact(returned_merge_inputs start en sn mid last parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M Active Fc Order Links Owned Room Reg Publish Heap LowKeep Body ltac:(lia) Ret Target Eq Run Exit Covered Through). }
pose proof(success_packet_gap en x site args rec parent msg M Cur ReadParent EntryGap Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj1(Prefix sn mid Path Eq Ch Run Mem Cl)) e Act)as Gap.
destruct(success_switch dir tx (w2n arr+128) owns en x site args M Covered Links Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj2(Prefix sn mid Path Eq Ch Run Mem Cl)))as(Caller & Reads).
exact(ordinary_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns
start en x z child rec parent prev site args body ls rt r Facts Cover KeyGap Lex Here Enter Eval End
(conj(proj1 Live)(caller_table_links_frame x call eq_refl Caller)) (covered_same _ _ _ _ x call eq_refl Reads) e Act (fun _=>Packed site args x body ls rt r z Lex Here Enter Eval End Cut
(conj(proj1 Live)(caller_table_links_frame x call eq_refl Caller)) e Act Fr Pop)
Gap (proj1(proj2 Live)) (proj2(proj2 Live))). }
destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
{ apply bool_decide_spec in Undo;subst f;intros _ _;exact(Replay site x args ls Lex Here). }
destruct Frames as(ev & slot & p & Ev & Slot & _ & _ & _ & Record).
intros _ _ _ _;split;[|exact(conj Links I)].
intros kid k A K;unfold active_child in A,Ev;rewrite Ev in A;injection A as <-.
rewrite Slot in K;injection K as <-;exact Record.
Qed.
End Driver.
End Qz345a.

Module Qz345b.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qz13e8 Qzeda Qz4f8 Qzef9 Qz2b8 Qzedb ProtectedGlobal Qz2b2.

Example checked_stack_ws:forallb(preserves_key(strlit "ws") 7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem stack_phrase_ws {F} stmt(s t:state 64 F) fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound (strlit "ws") 7 f ((proj1(forallb_forall _ _))checked_stack_ws f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Kx).
Qed.
End Qz345b.

Module Qz345c.
Import Qzd6c Qz1cb6.
Import Qz51 Qze5f Qz13e7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz21c2 Qz21c4 Qz1d71 Qz1d78 Qz1d6f Qz1d72 Qzd62 Qzdff Qz1 Qz1cad Qze7e Qz437 Qz436 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz115a Qz50 Qz334c Qz334d Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz13e9 Qz1cb2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.
Import Qz345b Qz3436 Qz3455 Qz33ab Qz3388 Qz340b Qz12f9 Qz2f5 Qz1a59 Qz1957.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma cache_frame s t:state_frame t=state_frame s ->Ready s ->Ready t.
Proof.
intros Same (A & C);split.
- exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same A).
- exact(live_child_frame initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Same C).
Qed.

Lemma cache_stack stmt s t fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow (Init & C);split.
- exact(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room stmt s t fuel r Static M Fr Run Flow Init).
- destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr (proj2 Init) Run Flow)as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B
(stack_phrase_ws stmt s t fuel r Static M Run Flow) _ C).
split;[intros i I;apply Keys;apply in_or_app;now right|exact W].
Qed.

Lemma cache_operand s t:mapped s ->operand_heap s t ->startup_stack t ev rec ->Ready s ->Ready t.
Proof.
intros M Op St (R & C);split.
- exact(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t M Op St R).
- destruct Op as(K & D & B & W).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B _ _ C).
+ now rewrite K.
+ split;[intros;now rewrite K|exact W].
Qed.

Theorem cache_account_tail input ctxt s0 k fb T chg (ext:bool) h t r lower root stack tail l (builder:Qzd62.builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1d.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->

(forall en z v aa ak,
reached fb h (account_lookup_body ext) en ->reached Qz1d.entry_call start (account_lookup_body ext) en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z) ->
Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Final & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(cache_operand h t Ms Done (proj1(proj1(proj2(proj2 Final)))) Init)|apply(cache_frame l1 t F1)].
pose proof(cache_operand h u1 Ms Keep1 (proj1(proj1(proj2(proj2 B1)))) Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(cache_frame l2 l1 F2).
pose proof(cache_operand u1 u2 M1 Keep2 (proj1(proj1(proj2(proj2 B2)))) Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Final & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(cache_operand u2 l2 M2 Done (proj1(proj1(proj2(proj2 Final)))) Rows2)|apply(cache_frame l3 l2 F3)].
pose proof(cache_operand u2 u3 M2 Keep3 (proj1(proj1(proj2(proj2 B3)))) Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(cache_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(cache_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1d.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Ready u5).
{ pose proof(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1(proj1 Rows4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 Rows4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(bal_warm,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O) _ Cold Cache).
intros world _ (Front & _) addr Lo Hi.
assert(Base:runtime_message_tables u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88) addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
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
apply(cache_frame last l3 Ft).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia) Ben Kaddr Body (cache_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(cache_stack T u6 last 3 r Ct (path_mapped _ _ _ _ Ms Next) Fr Tail Lf
(cache_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qz345c.

Module Qz345d.
Import Qz19d.
Import Qz67b Qz18d0 Qzd0d Qzd19 Qz162.
Import HostMemory.
Import Qz1a78 Qz46 Qzdb.
Import Qz4b Qz3341 Qz3343.
Import Qz30d3.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18d1 Qzd6b Qzd62 Qz3 Qz1 Qz18ed Qzd68 Qz436 Qz22 Qz45b Qz17 Qz18d3 Qz2ff Qz60f Qz67e Qz31f Qz7e Qz1a73 Qz30d4 Qz18e7 Qz18a4 Qz18be Qz1a3 Qzf0b Qz5 Qz1d Qzde9 Qz1830 Qz189c.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2d7d Qz2d7e.
Section ReadLinks.
Variable deploy:prog 64.

Theorem ordinary_linked_read (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz1d.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->
(forall (call:state 64 HostMemory.HostMemory) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst key) ->
(forall a,watch a ->w2n sponge_frontier<=w2n a /\input_nibble_order start a) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid /\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Bounds Cover Before Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(conj(proj1 result)(proj2(proj2 result))))(read_joint_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Included _ _ (or_intror(conj eq_refl eq_refl))) Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0117.Qz2d7e.pre_getter_checked]) caller_table_links mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 (proj1 Reg) H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound) Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(linked_getter_setters deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & Kept).
split;[exact L|split;[exact R|]].
intros a A;destruct(Cover a A)as(b & len & O & Fit);exact(Kept b len a O Fit).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(payment_witness_links child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) U P (proj1 Reg) Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Bounds a W)as(L & Order).
destruct(under_output_nibble input ctxt s0 k _ en child x a D Origin At Order)as(nib2 & Key2 & Gap2).
rewrite Bound in Key2;injection Key2 as <-.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet (w2n stop-w2n packet) ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End ReadLinks.
End Qz345d.

Module Qz345e.
Import Qz344a Qz3451 Qz3386 Qz1cb6.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qz1bf9 Qz18f8 Qz437 Qzd68 Qz436 Qz22 Qz17 Qz60f Qz67e Qz7e Qz2e8a Qz3452 Qz344e Qz30d3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz3453 Qz3454 Qz3256 Qz3255 Qz3254 Qz18a4 Qzf0b Qz67b Qz1 Qz1a59 Qz18bb.
Import Qz3 Qz189c.
Import Qz162 Qz4b Qz2ff.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz3455 Qz3437 Qz3388 Qz3456 Qz1cb6 Qz12f9 Qz2f5 Qz1a3 Qz50.
Import finite_map.
Import HostMemory.

Import Qz345d Qz344d Qz3346 Qz3345 Qz242d Qz2640 Qz1192 Qz334c Qz170c.
Theorem ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account) en ->reached Qz1d.entry_call start (function_body guestFn_get_account) en ->
evaluate((function_body guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

has_word en(strlit "addr")key ->w2n(block_key_address bs)+59<=w2n tx ->readable_key bs tx msg fence first en key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid /\
(forall world,witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links.
set(watch:=fun a:word 64=>exists world,witness_cache_after_workspaces start world /\w2n world<=w2n a /\w2n a+8<=w2n bs).
assert(Bounds:forall a,watch a ->w2n sponge_frontier<=w2n a /\input_nibble_order start a).
{ intros a (world & (Front & _ & _ & nib & K & Bound) & Lo & Hi).
split;[lia|intros q Q;rewrite K in Q;injection Q as <-;lia]. }
assert(Cover:forall a,watch a ->exists b len,owns b len /\contained_word b len a).
{ intros a (world & (Front & _) & Lo & Hi).
exists(n2w 88),(w2n bs+80-88);split;[apply Included;left;left;left;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
assert(Before:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a (world & _ & _ & Hi).
destruct(proj1 Reg)as(h & o & f & w & _ & _ & _ & B & T & F & _);lia. }
destruct Query as[Sep|Created].
- destruct(ordinary_linked_read _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg
(fun call dst R L Slot=>separated_account_query call bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first dst key
(runtime_subset call bs tx msg fence first _ owns R (fun p len H=>Included p len(or_introl H))) L Gap Slot Sep)
Bounds Cover Before Reg Links)as(R & L & Keep).
split;[exact R|split;[exact L|intros world W a Lo Hi;apply Keep;exists world;auto]].
- destruct(created_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Created Reg Links)as(R & L).
split;[exact R|split;[exact L|]].
destruct Created as(Al & _ & X & RX & Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1 Reg) RX)as Both.
pose proof(created_address_owned en bs tx msg fence first key wide Both (or_intror Address) Al)as Held.
assert(C:forall a,watch a ->exists b len,wide b len /\contained_word b len a).
{ intros a W;destruct(Cover a W)as(b & l & O & Fit);exists b,l;exact(conj(or_introl O)Fit). }
intros world W a Lo Hi.
refine(proj2(ordinary_read_low _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p l Q=>or_introl(Included p l Q))
(ex_intro _ key(conj Arg Held)) Bounds C (conj Both(proj2 Reg)))a _).
exists world;auto.
Qed.
End Qz345e.

Module Qz345f.
Import Qz19d.
Import Qz345e.
Import Qz344a Qz3451 Qz3386 Qz1cb6.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qz1bf9 Qz18f8 Qz437 Qzd68 Qz436 Qz22 Qz17 Qz60f Qz67e Qz7e Qz2e8a Qz3452 Qz344e Qz30d3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz3453 Qz3454 Qz3256 Qz3255 Qz3254 Qz18a4 Qzf0b Qz67b Qz1 Qz1a59 Qz18bb.
Import Qz3 Qz189c.
Import Qz162 Qz4b Qz2ff.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz3455 Qz3437 Qz3388 Qz3456 Qz1cb6 Qz12f9 Qz2f5 Qz1a3 Qz50.
Import finite_map.
Import HostMemory.

Import Qz345d Qz344d Qz3346 Qz3345 Qz242d Qz2640 Qz1192 Qz334c Qz170c.
Theorem ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account) en ->reached Qz1d.entry_call start (function_body guestFn_get_account) en ->
evaluate((function_body guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

has_word en(strlit "addr")key ->w2n(block_key_address bs)+59<=w2n tx ->w2n bs<=w2n arr+128 ->readable_key bs tx msg fence first en key ->
lookup_indexes en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
caller_table_links en ->G en ->caller_table_links mid /\G mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Base Query Ix G Links (Reg & Cold & Cache).
destruct(ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links)as(R & L & Low).
split;[exact L|split;[exact R|]].
assert(Frame:preserves_reservations en mid bs tx msg fence first).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations en bs tx msg fence first owns more (proj1 Reg) T)as Both.
destruct(ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p l Q=>or_introl(Included p l Q)) Arg Gap Query
(conj Both(proj2 Reg)) Links)as(Rw & _).
exact(runtime_subset mid bs tx msg fence first more wide (proj1 Rw)(fun p l H=>or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as M.
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_get_account,en) M eq_refl _ _ Run)
Frame _ (fun world _=>Low world) Cold Cache).
intros more T b len a O H (Lo & Hi).
pose proof(readable_key_reads bs tx msg fence first en key Query (proj2(proj2 Ix)))as Read.
refine(history_getter_tracked input ctxt s0 k en mid val lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Root U P Run Time ltac:(lia) key Read Arg Ix more T a _).
split;[lia|exists b,len;exact(conj O(conj Lo Hi))].
Qed.
End Qz345f.

Module Qz3460.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.

Import Qz3336 Qz3350 Qz333a Qz18f8 Qz18a4 Qz189c.
Import Qz1502.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem ordinary_get_code_words (s t:state 64 F)rv:
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+64<=w2n arr+128 ->G s ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->G t /\
forall p len a,owns p len ->contained_word p len a ->
(w2n a+8<=w2n bs \/w2n arr+128<=w2n a) ->memory t a=memory s a.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(registered_key_area u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_ & _ & _ & E & _);pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t key rv M Sk Fit Run)
as[(Same & Dom & Byte)|(u & mid & At & K & Gl & D & B & Write & Mark & Final & Dom & Byte)].
- split;[exact(Frame s t M Inv (f_equal fst Same)(f_equal snd Same) Dom Byte)|].
intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(registered_key_area s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot). }

pose proof(transient_query bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(owned_transaction_mark en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (table_address q) key (n2w 1) r owns spec
Cover Me (proj1 Ie)(proj2 Ie) Member ltac:(cbn;tauto) Bound Query Tab Key Val Ev)as(Done & Keep).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End (f_equal fst Final)(f_equal snd Final) Dom Byte)|].
intros p len a O Cell Outside.
rewrite(f_equal fst Final:memory t=memory mid),(f_equal memory Exit:memory mid=memory fin),
(Keep p len a O Cell),(f_equal memory Entry:memory en=memory u).
pose proof(proj1(proj1 Inv))as(hp & os0 & fs0 & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
pose proof(block_key_above_record bs ltac:(lia))as Above.
apply Write;unfold key in *;lia.
Qed.
End Lookup.
End Qz3460.

Module Qz3461.
Import Qz19d.
Import Qz345e.
Import Qz344a Qz3451 Qz3386 Qz1cb6.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qz1bf9 Qz18f8 Qz437 Qzd68 Qz436 Qz22 Qz17 Qz60f Qz67e Qz7e Qz2e8a Qz3452 Qz344e Qz30d3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz3453 Qz3454 Qz3256 Qz3255 Qz3254 Qz18a4 Qzf0b Qz67b Qz1 Qz1a59 Qz18bb.
Import Qz3 Qz189c.
Import Qz162 Qz4b Qz2ff.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz3455 Qz3437 Qz3388 Qz3456 Qz1cb6 Qz12f9 Qz2f5 Qz1a3 Qz50.
Import finite_map.
Import HostMemory.

Import Qz345d Qz344d Qz3346 Qz3345 Qz242d Qz2640 Qz1192 Qz334c Qz170c.

Import Qz3460.

Theorem ordinary_get_code_cache (start en mid:state 64 HostMemory.HostMemory) val bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
evaluate(function_body guestFn_get_code,en)=(Some(panSem.Return val),mid) ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
caller_table_links en ->G en ->caller_table_links mid /\G mid.
Proof.
intros M Sk Early Bounds Room Included Run G Links (Reg & Cold & Cache).
destruct(ordinary_get_code_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Room Bounds en mid val M Sk Early (conj Reg Links) Run)as((R & L) & Low).
split;[exact L|split;[exact R|]].
assert(Both:forall more,runtime_tables_owning en bs tx msg fence first more ->
runtime_tables_owning mid bs tx msg fence first more /\
forall b len a,more b len ->contained_word b len a ->w2n arr+128<=w2n a ->memory mid a=memory en a).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations en bs tx msg fence first owns more (proj1 Reg) T)as All.
destruct(ordinary_get_code_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Included p l Q)) Room Bounds en mid val M Sk Early (conj(conj All(proj2 Reg)) Links) Run)
as((Rw & _) & Keep).
split;[exact(runtime_subset mid bs tx msg fence first more wide (proj1 Rw)(fun p l H=>or_intror H))|].
intros b len a O C H;exact(Keep b len a (or_intror O) C (or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_get_code,en) (proj1 M) eq_refl _ _ Run)
(fun more T=>proj1(Both more T)) _ _ Cold Cache).
- intros more T b len a O Hi C;exact(proj2(Both more T)b len a O C (N.le_trans _ _ _ Hi(proj1 C))).
- intros world _ (Front & _) a Lo Hi.
refine(Low (n2w 88)(w2n bs+80-88)a _ _ (or_introl Hi)).
+ apply Included;left;left;left;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia.
Qed.
End Qz3461.

Module Qz3462.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1157 Qz1d6c Qz2235 Qz29af Qz1a59 Qzd62 Qz3 Qz1 Qz1d75 Qz436 Qz22 Qz1170 Qz116d Qz1192 Qz1155 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz50 Qz334e Qz334f Qz334c Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz1a2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz3344 Qz3351 Qz3336 Qz333a Qz18f8 Qz18a4 Qz189c Qz30d3 Qzd68 Qzd6b Qz1830.
Import Qz345f Qz3461 Qz3388 Qz33ab Qz18a0 Qz3060 Qz2640.
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem ordinary_external_cache input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
let Live:=fun x=>caller_table_links x /\Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in
Live ex ->Live ef.
Proof.
intros D start (out & Init & Path) U P Time Nib Sp Pl Early Addr Hi Fit Run Live Gex.
assert(Move:forall s t,state_frame t=state_frame s ->Live s ->Live t).
{ intros s t E (L & C);exact(conj(caller_table_links_frame s t E L)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t E C)). }
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Move ex en eq_refl Gex)as Gen.
pose proof(receipt_lookup_indexes en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset en bs tx msg fence first _ owns (proj1(proj1(proj2 Gen))) (fun p l Q=>Cover p l(or_introl Q))) (proj1 Gen) ltac:(lia))as Ix.
pose proof(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia) ltac:(lia)
(ex_intro _ out(conj Init(Qz1a3.reached_trans _ _ _ _ _ _ Path In)))
(Qz1a3.reached_trans _ _ _ _ _ _ At In) Body ltac:(lia) Room Cover eq_refl ltac:(lia) ltac:(lia) (or_introl(or_intror(conj Hi Fit))) Ix (proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(exists [(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(Move z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1(proj2 Ge2))) as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(ordinary_get_code_cache start en2 z2 v2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Me2 Sk Early Bounds Room Cover Body2 (proj1 Ge2) (proj2 Ge2))as G2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(Move u2 last2 Final).
exact(Move z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qz3462.

Module Qz3463.
Import Qzef9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d78 Qz1d81 Qz22c4 Qz1d72 Qz11a8 Qzd62 Qzdff Qzdb Qz1 Qz437 Qz93e Qz113c Qz22 Qz11f8 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qz7e Qz50 Qz334e Qz334d Qz684 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz340b.
Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.
Import Qz345c Qz3436 Qz3455 Qz3388 Qz12f9 Qz2f5 Qz1a59 Qz1957 Qzd6c Qz1cb6 Qz334d.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Theorem ordinary_copy_charge input ctxt s0 k q h t r lower root stack tail l (builder:builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ready t \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ready u /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(copy_binding_cells h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;exact(conj Done(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h t Ms H (proj1(proj1(proj2(proj2 Done)))) Init)). }
pose proof(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h u3 Ms H3 (proj1(proj1(proj2(proj2 B3)))) Init)as W3.
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec l3 t F3
(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_charge u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_charge u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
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
{ pose proof(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1(proj1 W4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 W4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(copy_warm,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O) _ Cold Cache).
intros world _ (Front & _) addr Lo Hi.
assert(Base:runtime_message_tables u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88) addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
Qed.
End Account.
End Qz3463.

Module Qz3464.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d81 Qz1d84 Qz21ab Qz1918 Qz11a8 Qzdff Qzdb Qz3 Qz1c12 Qzf95 Qz1d83 Qz46 Qz113c Qz1bb9 Qz45b Qz1bed Qz45f Qz1c9a Qz17 Qz13a3 Qzed6 Qz1c0b Qz1aab Qz2ff Qz31f Qz7e Qz461 Qz51 Qz334e Qz2e67 Qz5 Qz1d6a Qze5f Qz1d Qz1197 Qz162 Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz340b Qzef9 Qz13e5 Qz13e7.
Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.
Import Qz345c Qz3436 Qz3455 Qz3388 Qz12f9 Qz2f5 Qz1a59 Qz1957 Qzd6c Qz1cb6 Qz334d.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma ordinary_copy_expand (start x t o:S) root stack tail l (builder:Qzd62.builder_region) a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ready x ->Ready t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).

assert(All:forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
}
intros (W & C);split.
2:{ pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x t hp M Ptr Dom Be
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(expand_body,u)(proj1 M)eq_refl _ _ Body) _ C).
split;[exact All|exact Low]. }
exact(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be All Low (proj1 Sz) W).
Qed.
End Account.
End Qz3464.

Module Qz3465.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d81 Qz1d84 Qz21ab Qz1918 Qz11a8 Qzdff Qzdb Qz3 Qz1c12 Qzf95 Qz1d83 Qz46 Qz113c Qz1bb9 Qz45b Qz1bed Qz45f Qz1c9a Qz17 Qz13a3 Qzed6 Qz1c0b Qz1aab Qz2ff Qz31f Qz7e Qz461 Qz51 Qz334e Qz2e67 Qz5 Qz1d6a Qze5f Qz1d Qz1197 Qz162 Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import HostMemory.
Import Qz340b Qzef9 Qz1f11 Qz1233 Qz100d Qz466 Qz461.
Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.
Import Qz345c Qz3436 Qz3455 Qz3388 Qz12f9 Qz2f5 Qz1a59 Qz1957 Qzd6c Qz1cb6 Qz334d.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\CacheLive s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Context (h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Definition copy_end_ready (x:S):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\Ready x.
Lemma ordinary_buffer_end (x z:S) args p ls rt r:
mapped x ->copy_end_ready x ->copy_span x ev args ->
Qz7e.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros Mx (J & Buf & Cell) Span En Body Flow;pose proof(proj1 Mx)as Cy.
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
- exact(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room x z Mx
(conj G(conj D(conj B Low))) (proj1(proj1(proj1 Jz))) Cell).
Qed.

Lemma ordinary_copy_end (x z:S) r:
mapped x ->copy_end_ready x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H (I & Fp & K);pose proof(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room s t Ms
(conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal (fun mem=>mem a) (f_equal fst E:memory t=memory s))))) (proj1(proj1(proj1 It))) K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).

assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u /\P u /\memory_globals y=memory_globals u /\memaddrs y=memaddrs u /\be y=be u).
assert(Shift:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0 (w & Mw & Pw & Ew & Dw & Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u (w & Mw & Pw & Ew & Dw & Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I & Fp & K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(mapped_preserved _ _ _ _ Body Mu)|split;[|auto]].
exact(ordinary_buffer_end u y args p ls rt o Mu
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->launch_flow r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(checked_effects_sound copy_guard x Lift Shift Allow Calls M copy_guard Check x o t
(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl))))) E Flow). }
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End Qz3465.

Module Qz3466.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1d6c Qz1d81 Qz1d82 Qz20c0 Qz20c5 Qz20c6 Qz1d84 Qz224a Qzd62 Qzdb Qz3 Qz1 Qz1cad Qze7e Qzf95 Qz1d76 Qz436 Qz46 Qz113c Qz22 Qz45b Qz1bed Qz1c9a Qz1f25 Qz2ed4 Qz17 Qz946 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz51 Qz334e Qz3408 Qz3409 Qz340a Qz2e67 Qz684 Qz1a3 Qz5 Qz1d Qz1197 Qz9ec Qz1a2 Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz340c Qz340d Qz340e Qzef9 Qzd62.
Import Qz340f Qz1d76 Qz18f8 Qzdfe Qz9ec.
Import Qz30d3.
Import Qz51 Qze5f Qz13e7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz21c2 Qz21c4 Qz1d71 Qz1d78 Qz1d6f Qz1d72 Qzd62 Qzdff Qz1 Qz1cad Qze7e Qz437 Qz436 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz115a Qz50 Qz334c Qz334d Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz13e9 Qz1cb2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.

Import Qz3344 Qz1cb4 Qz390 Qz2a5 Qzd6b Qzd68 Qz1830 Qz18be Qz436 Qz22 Qz3.
Import Qz3410 Qz340b Qz20bf.
Import Qz345c Qz3462 Qz3388 Qz3463 Qz3464 Qz3465.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.



Theorem ordinary_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

fb=function_body guestFn_op_extcodecopy ->copy_ready h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z0) ->finish_or_error r ->lower<=clock z0 ->
let G:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\G h) ->Ready z0 /\G z0.
Proof.

intros D start U P Nib Sp Pl Bounds Order Early (out & Init & Path) Room Sub -> Copy Buf Bh Run Good Low G Rh.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=function_body guestFn_op_extcodecopy)in *.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).

destruct(ordinary_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k copy_after_warm h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(proj2 Done). }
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
pose proof(ordinary_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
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
assert(FnCode:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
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

pose proof(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec y en Frame WatchY)as WatchEn.
assert(O:under_output start (function_body guestFn_ext_code_of) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia) Ben Kaddr Body (proj1 WatchEn))as ReadyZ.
pose proof(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P ltac:(lia) Nib Sp Pl Early Kaddr Hi Fit Body
(conj(proj1(proj2(proj1(proj1 WatchEn))))(proj2 WatchEn)))as Gz.
pose proof(conj ReadyZ (proj2 Gz))as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Copy h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }

destruct(ordinary_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room h root stack tail l N u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec z u eq_refl WatchZ)))
Span Tail Good)as(_ & _ & Field).
exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec fin z0 (eq_trans F Ft) Field).
Qed.
End Account.
End Qz3466.

Module Qz3467.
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
Import Qz472 Qzed7 Qz464 Qz224b Qz1d80 Qz1f11 Qz1d95 Qz1d98 Qz1d97 Qzdb Qz3 Qz1 Qz2e5e Qz2df Qz2da Qz13d6 Qz13ce Qz1704 Qz16f5 Qz16ff Qz1bf Qz46 Qze5 Qz1cb1 Qz22 Qz1ba9 Qz1baa Qzd57 Qz45b Qz1bed Qz1017 Qz2e66 Qz17 Qzdfe Qz1bdc Qz90 Qz2ff Qz10 Qz7e Qzf17 Qz50 Qz51 Qz2e58 Qz1233 Qz1919 Qz5 Qz1cd2 Qz100d Qz1d Qzc Qz1b14 Qz9ec Qz6b7 Qzed0 Qz4b.
Import Qz2e67 Qz2e69 Qzd6c.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3436 Qz946.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

(* Both exits of a routed opcode keep the cache. The error handler
   writes scratch words, disjoint from the heap even after growth. *)
Lemma ordinary_routed_cache (a out:S) ev rec op name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall h y r,reached frame_dispatch_call a body h ->
state_frame h=state_frame a ->evaluate(body,h)=(r,y) ->finish_or_error r ->
lower<=clock y ->G h ->startup_stack y ev rec /\G y) ->
evaluate(frame_dispatch_call,a)=(None,out) ->lower<=clock out ->G a ->G out.
Proof.
intros Route Lookup Fetch M Fe Gap Low Body Call Time Live.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry frame_dispatch_call a a out _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
set(P:=fun x:S=>startup_stack x ev rec /\G x).
assert(Pcl:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (St & R);split;[change(startup_stack(state_frame y)ev rec);now rewrite SF|exact(move x y SF R)]. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call a en z op _ _ ret Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen frame_dispatch_call a en z op _ _ exn Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(move z (set_locals(locals a)z) eq_refl (proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Rz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 Rz))as(hp & os & fs & warm & Ptr & _).
apply(move u out End).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room entry u hp Mz Ptr Dom Byte _ _ (move z entry eq_refl Rz)).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry) (proj1 Mz) eq_refl _ _ Exec).
+ split;[exact Keys|intros p Bound;apply Words;lia].
Qed.
End Driver.
End Qz3467.

Module Qz3468.
Import Qz18a0.
Import Qz3 Qzdb Qz1.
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
Import Qz242d Qz2480 Qz2ee2 Qz13d6 Qz13ce Qz436 Qz1bf Qze5 Qz1cb4 Qz1cb1 Qz22 Qz1192 Qz1bed Qz2ed3 Qz17 Qz946 Qz90 Qz2ff Qz2f0b Qz2ee1 Qz2f0a Qz60f Qz7e Qz51 Qz334c Qz2e67 Qz2e6a Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz2f8c Qz1d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3344 Qz3345 Qz3346 Qz30d3 Qzd6b Qzd68 Qzd62 Qz18a4 Qz189c Qz1830 Qz333a Qz2e8f Qz13e8 Qz13e9 Qz9ec Qz2640 Qzef9 Qz45b Qz18f8 Qz50 Qz13ce.

Import Qz345b Qz3436 Qz345f Qz3388 Qz33ab Qz1957.
Section Self.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.

Theorem ordinary_selfbalance_handler input ctxt s0 k lower (h t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
under_output start (function_body guestFn_op_selfbalance) h ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
executing_stack_state h ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
let CacheLive:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(caller_table_links h /\CacheLive h) ->evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
executing_stack_state t ev rec /\(caller_table_links t /\CacheLive t).
Proof.
intros D start builder U P (out & Init & Path) Nib SpongePl Pl (BL & LB & BA & AT & AF) GapKey St Fr Gap Ix T CacheLive Rh Body Good Low.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & CapEnd & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }

refine(selfbalance_fee_body _ h h t ev cm target r
(fun x=>executing_stack_state x ev rec /\(caller_table_links x /\CacheLive x)) (reached_root _ _) Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q))) _ _ _ (conj St Rh) Body Good).
- intros x y Eq (Stx & Rx);split.
+ change(executing_stack_state(state_frame y)ev rec);now rewrite Eq.
+ split.
* exact(Qz18a0.caller_table_links_frame x y Eq (proj1 Rx)).
* exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x y Eq (proj2 Rx)).
- intros stmt x y o fuel Check Mx (Stx & Rx) Step Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr (proj1 Stx) Step Flow)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & _ & Bt & _).
split.
+ assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(below_slot x ev rec _ Fr Gap Stx L)as(Clear & _ & Cell).
exact(proj1(phrase_cell stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+ pose proof(proj1(proj1(proj2 Rx)))as(hp & os & fs & wm & H & _ & Max & _).
assert(K:forall i,List.In i catalog_opcode_keys ->FLOOKUP(globals y)i=FLOOKUP(globals x)i).
{ intros i I;apply Keys;apply in_or_app;now right. }
split.
* refine(proj2(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H K _ (conj(proj1(proj2 Rx))(proj1 Rx)))).
intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
* refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Own Room x y hp Mx H Dom Bt (stack_phrase_ws stmt x y fuel o Check Mx Step Flow) _ (proj2 Rx)).
split;[exact K|exact W].
- intros en z v Site (mid & Fee & Eq) Arg Q Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1 St)) Fr Fee Eq)as Outer.
pose proof Outer as(Dom & B & Keys & Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first (proj1 Ix) Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & SpBound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Body Get)as Time.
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

split;[exact Stack|].
assert(O:under_output start (function_body guestFn_get_account) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
exact(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia) ltac:(lia) O Hit Get ltac:(lia) Room Cover Arg GapKey ltac:(lia)
(readable_key_regions bs tx msg fence first h en target Pass Key) (proj2 EnIx) (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End Qz3468.

Module Qz3469.
Import Qz3462 Qz1502.
Import Qz340f Qz1d76 Qz18f8 Qzdfe Qz9ec.
Import Qz30d3.
Import Qz51 Qze5f Qz13e7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz21c2 Qz21c4 Qz1d71 Qz1d78 Qz1d6f Qz1d72 Qzd62 Qzdff Qz1 Qz1cad Qze7e Qz437 Qz436 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz115a Qz50 Qz334c Qz334d Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz13e9 Qz1cb2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2e8f Qz30fd Qz3338 Qz18a4 Qz189c Qz13e8 Qz67b Qz162.

Import Qz3344 Qz1cb4 Qz390 Qz2a5 Qzd6b Qzd68 Qz1830 Qz18be Qz436 Qz22 Qz3.
Import Qz3410 Qz340b Qz20bf.
Import Qz345c Qz345f Qz3388.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.


Theorem ordinary_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(fb=function_body guestFn_op_balance \/fb=function_body guestFn_op_extcodehash \/fb=function_body guestFn_op_extcodesize) ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z) ->finish_or_error r ->lower<=clock z ->
let Live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\Live h) ->Ready z /\ Live z.
Proof.
intros D start U P Nib Sponge Pl Bounds Early (out & Init & In) Room Sub Kind Bh Run Good Time Live Rh.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Core:forall en t v a b,
reached fb h (function_body guestFn_get_account) en ->
reached Qz1d.entry_call start (function_body guestFn_get_account) en ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),t) ->
(Ready en /\Live en) ->Ready t /\Live t).
{ intros en t v a b Site Root Low Inv Key Body (Re & Ce).
assert(Origin:under_output start (function_body guestFn_get_account) en)
by exact(ex_intro _ out(conj Init(Qz1a3.reached_trans _ _ _ _ _ _ In Site))).
split.
- exact(ready_balance_getter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia) ltac:(lia) ltac:(lia) Origin Room Sub Root Low Inv Key Body Re).
- pose proof Inv as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t v _
D U P Nib Sponge Pl ltac:(lia) ltac:(lia) Origin Root Body Low Room Sub Key ltac:(lia) ltac:(lia)
(or_introl(or_intror(conj Hi Fit))) Ix (proj1(proj2(proj1 Re))) Ce)). }
destruct Kind as[->|[->| ->]].
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ bal_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_balance_shape (proj1 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ Qz1d6c.hash_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape (proj2 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- refine(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ size_tail size_charge true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape (proj1 size_checks) (proj2 size_checks) Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time _).
intros en t v a b Site Root Low Inv Key Body (Re & Ce).
assert(Origin:under_output start (function_body guestFn_ext_code_of) en)
by exact(ex_intro _ out(conj Init(Qz1a3.reached_trans _ _ _ _ _ _ In Site))).
pose proof(proj1(proj1 Ce))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
split.
+ exact(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early Origin Room Sub Root Low Inv Key Body Re).
+ pose proof Inv as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en t v lower _ D Origin U P Low Nib Sponge Pl Early Key Hi Fit Body (conj(proj1(proj2(proj1 Re))) Ce))).
Qed.
End Account.
End Qz3469.

Module Qz346a.
Import Qz3466 BBCopy Qz113c Qz1502 Qzdfe.
Import Qzd8a.
Import Qz18a0.
Import Qz3 Qzdb Qz1.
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
Import Qz242d Qz2480 Qz2ee2 Qz13d6 Qz13ce Qz436 Qz1bf Qze5 Qz1cb4 Qz1cb1 Qz22 Qz1192 Qz1bed Qz2ed3 Qz17 Qz946 Qz90 Qz2ff Qz2f0b Qz2ee1 Qz2f0a Qz60f Qz7e Qz51 Qz334c Qz2e67 Qz2e6a Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz2f8c Qz1d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3344 Qz3345 Qz3346 Qz30d3 Qzd6b Qzd68 Qzd62 Qz18a4 Qz189c Qz1830 Qz333a Qz2e8f Qz13e8 Qz13e9 Qz9ec Qz2640 Qzef9 Qz45b Qz18f8 Qz50 Qz13ce.

Import Qz345b Qz3436 Qz345f Qz3388 Qz33ab Qz1957.

Import Qz1f55 Qz13a3 Qz3467 Qz3468 Qz3060 Qz1cd2.


Import Qz1d6c Qz3469 Qz30fd.

Definition ordinary_balance_entry (pre:S) bs pl rows n bo arr tx log buf dir msg fence first owns :=
caller_table_links pre /\covered_reads dir (w2n arr+128) (w2n tx) owns pre /\
exists root stack ev rec tail l aa ak,
bal_inv pre root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak pre.

Theorem ordinary_balance_dispatch input ctxt s0 k lower (pre a b:S) op bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
under_output start frame_dispatch_call a ->mapped a ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n bo ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
state_frame a=state_frame pre ->
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns ->
banked_buffer_head start pre ->(op=60 ->copy_ready a) ->
(op=60 \/(op=49 \/op=63 \/op=59)) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P (out & Init & Reach) M Nib Sponge Pl Bounds Key Base Room Equal
(Links & Covered & root & stack & ev & rec & tail & l & aa & ak & Inv) Bank Copy Byte Fetch Call Time G Ga.
pose proof Inv as(Nest & ( (X & _) & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In op simple_ops)by(destruct Byte as[->|[->|[->| ->]]];cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec op _ _ (simple_route op Simple)(simple_fn op Simple) Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
pose proof(bal_inv_frame pre pre h root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak E Inv)
as(N & (Xh & Res & _) & Handles).
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof(covered_same dir (w2n arr+128) (w2n tx) owns pre h E Covered)as C.
pose proof Bounds as(_ & _ & BA & _).
destruct Byte as[IsCopy|Byte].
{ subst op.
destruct Bank as(e & d & rest & rt & st & ((Act & _) & _) & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 X))as Act0;unfold active_child in Act,Act0;rewrite Act0 in Act;injection Act as <-.
assert(Bf:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);now rewrite E).
assert(Cp:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Frame.
apply(Copy eq_refl);change(active_child(state_frame h)child)in A;now rewrite Frame in A. }
pose proof(proj1(proj1 Gh))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
pose proof Bounds as(_ & _ & _ & AT & _).
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
destruct(ordinary_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds Order ltac:(lia)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Room Base eq_refl Cp Bf
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles)) Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh))) Gh))as((_ & Stack) & Post).
exact(conj Stack Post). }
assert(Kind:function_body(simple_decl op)=function_body guestFn_op_balance \/function_body(simple_decl op)=function_body guestFn_op_extcodehash \/function_body(simple_decl op)=function_body guestFn_op_extcodesize)
by(destruct Byte as[->|[->| ->]];[left|right;left|right;right];reflexivity).
destruct(ordinary_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds ltac:(lia)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Room Base Kind
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles)) Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh))) Gh))as((_ & Stack) & Post).
exact(conj Stack Post).
Qed.
End Qz346a.

Module Qz346b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1a59 Qz18f8 Qz1c6 Qz113c Qz13c1 Qz2a3 Qz13a3 Qz7e Qzf17 Qz50 Qz30c3 Qz30cc Qz1b0a Qzd6c Qz5.
Import Qz31a2 Qz3033 Qz302c Qz3031 Qz2e8d Qz3060 Qz189c Qz2ed3 Qz9ec Qz242d Qz436 Qzf0b Qz60f.
Open Scope N_scope.

Import HostMemory.
Import Qz346a Qzd8a Qz30e8 Qz30fd Qz2ea6 Qz2ea9 Qz2e3 Qzf43.
Local Opaque evaluate guest_table guestAst.

(* Recover both account entry conditions from the existing packet and
   journal histories, without assuming facts at any handler return. *)
Lemma ordinary_account_entries (start head pre:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf dir msg fence first owns (Live:state 64 HostMemory.HostMemory->Prop):
Qzf43.driver_prefix head pre ->Live pre ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
receipt_root_query head msg owns ->
runtime_tables_owning pre bs tx msg fence first owns ->
covered_reads dir (w2n arr+128) (w2n tx) owns pre ->
(caller_table_links pre /\forall ev,active_child pre ev ->readable_target bs tx msg fence first pre ev) /\
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns.
Proof.
intros Prefix LiveHere (((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) &
(Full & Pack & Owned & _) & Targets & Journal) Query Rt Covered.
destruct(Journal Prefix LiveHere pre eq_refl)as(_ & _ & _ & _ & (e & r & aa & ak & _ & _ & _ & Links) & Core & Caller & _).
pose proof Links as((EvA & CurA & _) & T & _).
pose proof(proj1 X)as(Ev & Cur & _).
unfold active_child in EvA,Ev;rewrite Ev in EvA;injection EvA as <-.
rewrite Cur in CurA;injection CurA as <-.
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
split.
- split;[exact Caller|].
intros child H;unfold active_child in H;rewrite Ev in H;injection H as <-.
destruct(classic(saved_target pre ev rec tail))as[Saved|Fresh].
+ exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
+ exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Fresh)).
- split;[exact Caller|split;[exact Covered|]].
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
exists root,stack,ev,rec,tail,l,aa,ak.
exact(conj Nest(conj(conj Xi(conj(proj2 AllRes ev rec tail Chain)(fun _ _=>eq_refl)))
(conj Links(handles_from_core pre _ _ _ _ _ _ _ _ _ _ _ _ T Core)))).
Qed.
End Qz346b.

Module Qz346c.
Import Qz2ecf Qz31db Qz2ea4 Qz2f1f.
Import Qz33ff.
Import Qz3400.
Import Qz3401 Qz473.
Import Qz3402 Qz2ecd Qz1c3f Qz20b8.
Import Qz3403.
Import Qz30ef Qz3406 Qz3260.
Import Qz2ed3 Qz3407 Qz302c Qz242d Qz67e.
Import Qz3411 Qz113c.
Import Qz1502 Qzdfe.
Import Qz45b.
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
Import Qz18a0 Qz2094 Qz2095 Qzd62 Qz1 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1bf Qz1c5 Qz1c6 Qz2e3 Qzd8a Qz190c Qzf Qz2a3 Qz13a3 Qz2ea9 Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3413 Qz2b72 Qz341a Qz2e8f Qz30e8 Qz2e8e Qz2ea6 Qz18a4 Qz18a9 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz162 Qz189c Qz4b.
Import Qz1ba9 Qz9ec.
Import Qz3024 BBCopy Qz113c.
Import Qz341c Qz3260 Qz30ef.
Import Qz341d Qz2e83 Qz242d Qz302c Qz3031 Qz3033 Qzd6b Qzf0b Qzd57 Qz3060 Qz3143 Qz22.
Import Qz341e Qz455 Qz454 Qz44c Qz2ff Qz17.
Import Qze5 Qz3414 Qz3001.
Import Qz3424 Qz3425 Qz30d3 Qz1d6c Qz1830 Qz436 Qzf23.
Import Qz30fd.
Import Qz3421 Qz3423 Qz62f Qz437 Qz60f.
Import Qzd68 Qz1a3.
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

Import Qz2e5e Qz1ba9 Qz1baa Qz341f Qz3420 Qz33ac Qz16ff Qz3143 Qz1d Qze5 Qz9ec Qzd57 Qz50 Qz12c7.
Import SourceSemantics.

Import Qz3426 Qz1ace Qz13d6 Qz1a59 Qz2e3 Qz13ce Qz3388 Qz33ab Qz31a5 Qz31a0 Qz30c7 Qz319a Qz31c3 Qz31c2 Qz2e83 Qz1cb6 Qz2f5 Qz2ea6 Qz313d Qz30c3 Qz30e7 Qz21c2 Qz3040 Qz1b0a Qz1b90 Qz1b19 Qz2061 Qz13a3 Qz3260 Qz30c0 Qz3020.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz18a9 Qz31dd Qz33ad Qz3141 Qz250 Qzc Qz10 Qz457 Qz1c2 Qz7f.
Definition ordinary_launch_path (head pre a b:S) lower:=
exists pc,let y:=leave_dispatch(dec_clock pre)b pc in
evaluate(frame_iteration,dec_clock pre)=(None,y) /\enters_loop frame_guard y=true /\
lower+1<=clock y /\a=frame_call_state(before_selection(dec_clock pre))pc /\
eval(dec_clock pre)(gas_load(strlit "ev")0)=Some pc /\
forall j,~cleanup_step(dec_clock pre)y j.

Lemma ordinary_launch_pins input ctxt s0 k lower (head pre a b:S) bs pl rows n bo arr tx log buf msg fence first owns (Live:S->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->
unpaired_releases_from Qz1d.entry_call start (lower+1) ->saved_pair_words Qz1d.entry_call start (lower+1) ->
receipt_root_query head msg owns ->
launch_storage_ready start (lower+1) ->
(forall p len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first p len ->owns p len) ->
Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->
ordinary_launch_path head pre a b lower ->
Live pre ->payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
storage_chains bs pl rows n bo arr tx log buf msg fence first pre ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->List.In(w2n op)launch_bytes ->
runtime_tables_owning pre bs tx msg fence first owns ->
runtime_tables_owning b bs tx msg fence first owns ->caller_table_links b ->
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Init U P Query Launch Base Prefix On (pc & Iter & Again & High & -> & Pc & NC)
AtHead Head Storage Site Fetch Run No Writer Byte Pre Post Links.
set(y:=leave_dispatch(dec_clock pre)b pc)in *.
destruct(source_work_total statement_steps frame_iteration(dec_clock pre))as(j & W).
set(R:=fun x:S=>runtime_tables_owning x bs tx msg fence first owns /\caller_table_links x).
assert(Tables:forall x,R x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x).
{ intros x (T & L);exact(conj T(conj(runtime_subset x bs tx msg fence first _ _ T Base)L)). }
destruct Head as(Bank & Packet & Targets & Journal).
destruct(Journal Prefix AtHead pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
assert(Old:protected_driver start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct Packet as(F & B & O & Order);exact(conj F(conj B(conj O(conj Order Storage)))). }
assert(H:payment_active_head start head bs pl rows n bo arr tx log buf msg fence first R pre).
{ exact(conj Bank(conj Packet(conj Targets(fun p _=>Journal p AtHead)))). }
assert(Final:R y)by(exact(conj (preserve_reservations_frame b y bs tx msg fence first eq_refl owns Post)
(caller_table_links_frame b y eq_refl Links))).
exact(proj2(proj2(dispatch_launch_motion input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns R
D Init U P Query Tables Launch pre y j Prefix On Iter Again High W (conj Pre Caller) Final Old H
pc b op (NC j) Pc Site Fetch Run eq_refl No Writer Byte))).
Qed.
End Qz346c.

Module Qz346d.
Import Qz21b1 Qz2094 Qz1911 Qz1cc3 Qz1cba Qz18a0.
Import Qz1a3.
Import Qz13d6.
Import Qz1.
Import Qz3 Qz1b09 Qz46.
Import Qzf0b.
Import Qz2ea4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f8b BBCopy Qz20b0 Qz20b3 Qz20b8 Qz2380 Qz1a59 Qz1f4f Qzdb Qz13d2 Qz1b19 Qzd91 Qz1bf Qz2e3 Qz113c Qz17 Qz13a3 Qz2ff Qz1c3f Qz1c41 Qz7e Qz50 Qz51 Qz30c0 Qz2ea5 Qz2ecd Qz2ea6 Qz2ea3 Qz1b90 Qz1b0a Qz5 Qz1d Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1f59 Qz20b8 Qz1f55 Qz12c7 Qz13ce Qze5 Qzd8a Qz2b72 Qz3261 Qz3422 Qz33ac Qz90.
Import lemmas.
Import asm.
Import list.
Import extra.


Import Qz3423 Qz3020 Qz3388 Qz30ef Qz319b Qz2e71 Qz329b Qz1eef Qz1cc4 Qz1f3c Qz1f40 Qz2640 Qz3385 Qz2e8f Qz18a4 Qzd6c Qzd62 Qz9ec Qzd6b Qz67b Qz162 Qz4b Qz3455 Qz1a73 Qz189c.
Import ListNotations.

Definition ordinary_log_entry (start pre:S)bs tx msg fence first dir:=
caller_table_links pre /\packet_full_head start pre /\receipt_packet_stack pre msg /\
packet_owner pre bs tx msg fence first /\guest_arenas pre /\
history_read_limit pre dir (w2n tx) /\
forall ev rec tail,current_chain pre ev rec tail ->packet_cache_gap msg pre ((ev,rec)::tail).

Theorem ordinary_log_dispatch (start pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (op:word 8) lower:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->state_frame a=state_frame pre ->
banked_buffer_head start pre ->ordinary_log_entry start pre bs tx msg fence first dir ->
copy_ready a ->driver_stack_placed a ->
owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n(block_key_address bs) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros M Site In Same Bank (Links & Full & Floor & Own & Arena & Limit & Gap) Copy Stack Owned Room Bound Fetch Call Cut G
(Reg & (world & item & Loc & Placed & Cache & Journal & Group) &
(u & q & more & bytes & Region & MsgGap & Packet & Size & Work & Place & L & Away & Clear & Tables)).
destruct(live_cache_unique a world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)packet_writers)by(destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto).
assert(Transfer:forall wide:word 64->N->Prop,wide packet(w2n stop-w2n packet) ->
runtime_tables_owning a bs tx msg fence first wide ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros wide P T.
pose proof(packet_log_handler start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide op lower
M Site In Same Bank Full Floor Own Arena Copy Limit)as Handler.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower Ma Writer Handler)as Leaf.
exact(proj1(proj1(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a b op lower
Fetch Ma P Room Leaf Call Cut (conj(conj(conj T(proj2 Reg))(caller_table_links_frame pre a Same Links)) Stack)))). }
assert(Move:forall X,runtime_tables_owning a bs tx msg fence first X ->runtime_tables_owning b bs tx msg fence first X).
{ intros X T;pose proof(join_reservations a bs tx msg fence first owns X (proj1 Reg) T)as Both.
exact(runtime_subset b bs tx msg fence first X _ (proj1(Transfer _ (or_introl Owned) Both))(fun p k H=>or_intror H)). }
split;[exact(Transfer owns Owned(proj1 Reg))|].
assert(Key:cache_key_apart world item bs /\w2n world+40<=w2n bs).
{ pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Fit & _).
pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
split;[|lia].
intros p len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Loc p len Seg)as([Low|High] & _);lia. }
destruct Key as(Apart & Small).
assert(Prefix:cache_prefix a world item (block_key_address bs) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ refine(cache_owned_return a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len R;specialize(Apart p len R);unfold segment_apart in *;lia. }
destruct Bank as(ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _).
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Inv) & _).
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Floor Own)
ev rec tail Chain ev rec (or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Ia:xinv ev rec tail l a)by(change(xinv ev rec tail l (state_frame a));now rewrite Same).
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Same).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Same).
assert(Ga:packet_cache_gap msg a ((ev,rec)::tail)).
{ change(packet_cache_gap msg (state_frame a) ((ev,rec)::tail));rewrite Same;exact(Gap ev rec tail Chain). }
destruct(receipt_log_cache start a b root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first world item (block_key_address bs)
M Site Range Fetch Nest Ia Ba Aa Copy (reserved_log_transfer pre a bs tx msg fence first ev Same Res) Ga Small Loc Prefix Placed Call)as(Pl & Li).
split.
- exists world,item;exact(conj Loc(conj Pl(conj Li(conj Journal(Move _ Group))))).
- exists world,item,more,bytes;exact(conj Region(conj MsgGap(conj Packet(conj Size(conj Work(conj Pl(conj Li(conj Away(conj Clear(Move _ Tables)))))))))).
Qed.
End Qz346d.

Module Qz346e.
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
Import Qzd6b Qzdb Qz3 Qz1bf9 Qz1 Qz46 Qzd57 Qzdd9 Qz17 Qz2ff Qz7e Qz50 Qz18a1 Qzdeb Qzddf Qzefd Qz17a3 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qz4b.
Import Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

(* Protect an owned cell on either side of the key workspace.
   The original ordinary_journal_word only covers cells above it. *)
Definition ordinary_journal_word {F}(s:state 64 F)bs tx (log:word 64) msg fence first addr:=
exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\((w2n addr+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n addr) /\
~(w2n log<=w2n addr<w2n log+journal_bytes)) /\contained_word b len addr.

Lemma ordinary_packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp stop log ->
ordinary_journal_word s bs tx log msg fence first addr ->
ordinary_journal_word t bs tx log msg fence first addr /\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W (owns & b & len & Rt & O & L & Cell).
pose proof(combine_runtime_regions s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists (fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+ exact(reserved_tables_across_journal s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After
(or_intror Reg) Bs Ts Dom Byte (fun a K A=>W a (or_introl K) A)).
+ exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & Gap & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold contained_word in Cell;apply W;[left;lia|].
exact(proj2 L).
Qed.

Lemma ordinary_packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:
ordinary_journal_word s bs tx log msg fence first addr ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
memory t addr=memory s addr.
Proof.
intros(owns & base & len & R & Own & Above & Cell) Member Field M T Body.
pose proof R as(hp & old & fresh & warm & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds).
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)as(pre & row & post & Rows & Binding).
pose proof Binding as((_ & Actual) & _ & _).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready & Apart).
destruct(Bounds _ _ Own)as(Lo & Size & End).
destruct Body as[(key & value & K & V & Run)|Run].
- exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
- apply(runtime_delete_writes s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold contained_word,segment_apart in *;lia.
Qed.

Lemma ordinary_packet_jset {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
ordinary_journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(returning_jset_writer_frame root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity) Domain Byte Frame Item)as(Next & Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:gas_cell en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold gas_cell;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory(state_frame t)addr=memory s addr);rewrite End.
exact(eq_trans (ordinary_packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member Slot (path_mapped _ _ _ _ Map At) Te (or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval)))))) Keep).
Qed.

Lemma ordinary_packet_jdel {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
ordinary_journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & Stop & Al & Span & Bs & Ts & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(state_frame t)addr=memory s addr);rewrite End.
destruct(ordinary_packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next & Keep).
exact(eq_trans (ordinary_packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member (eq_trans(Old _ (transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen) Table (or_intror Eval)) Keep).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import Qzd6b Qzdf9 Qz2f9 Qz464 Qz2a0 Qz1a59 Qz1d96 Qz1cc0 Qz101c Qz3 Qz1bf9 Qz16db Qz1d73 Qz17e Qz16f6 Qz16f2 Qz16f4 Qz1710 Qz16f5 Qze5 Qz16e9 Qz1688 Qzd57 Qz45b Qz17 Qzdfe Qz944 Qz63 Qz1793 Qz945 Qz1647 Qz1242 Qz31f Qz7e Qz50 Qz2e76 Qzd6c Qzf0b Qz5 Qz67b Qz13ac Qz100d Qz9ec Qz6b7 Qz6b0 Qz162 Qz8c Qz12b9 Qz4b.
Import Qz16ea.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qz1242.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qz1242.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qz1242.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma ordinary_packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:
state_frame y=state_frame x ->ordinary_journal_word x bs tx log msg fence first addr ->ordinary_journal_word y bs tx log msg fence first addr.
Proof.
intros Eq (owns & b & n & R & Rest).
exists owns,b,n;exact(conj(preserve_reservations_frame x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem ordinary_owner_jcall_packet {F}(u t:state 64 F) g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
Qz7e.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
ordinary_journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->) Before After Hg En Run Item.
destruct(jrow_entry u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(rt_same u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz16f2.jset_lookup)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(ordinary_packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V (reached_root _ s) Run (ordinary_packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz16f2.jdel_lookup)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(ordinary_packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K (reached_root _ s) Run (ordinary_packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem ordinary_transient_journal_packet {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
Qz7e.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
ordinary_journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(set_transient_jcall e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:evm_quiet_fn g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return u t g args b ls rt r (proj1(proj1 Owner)) Quiet Enter Run Flow)
as(ret & ->).
exact(ordinary_owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition ordinary_journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach transient_body e (panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
ordinary_journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma ordinary_transient_packet_tail {F}(e:state 64 F) bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->ordinary_journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz7e.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
exact(ordinary_transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L (conj eq_refl eq_refl) Kind En Body Logic.I Item).
Qed.

Theorem ordinary_transient_packet_word {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
ordinary_journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(ordinary_transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
destruct Item as(owns & base & len & Rt & O & High & Cell).
pose proof Rt as(hh & _ & _ & _ & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(E:hh=h)by(unfold heap_ptr_at in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold contained_word in Cell;lia. }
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
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(proj1 High)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & Be2 & _).
pose proof(combine_runtime_regions e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k).
assert(R2:runtime_tables_owning x2 bs tx msg fence first wide).
{ refine(owning_storage_key_frame e x2 bs tx msg fence first wide Both _ (proj1 Order)(proj2 Order) _ _ _ _).
- right;left;apply Qzdf9.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:ordinary_journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(store_eval_frame _ _ _ _ E5)as(_ & G5 & _ & Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[lia|].
change(w2n h+8*4<dimword 64);rewrite limit_val in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4' & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:runtime_tables_owning x5 bs tx msg fence first wide).
{ refine(reserved_tables_across_older_frame x2 x5 bs tx msg fence first h (heap_next h (n2w 32)) wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold heap_ptr_at;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:ordinary_journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest Item5)(Keep a (Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem ordinary_tstore_site_packet {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz7e.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
ordinary_journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(ordinary_transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run (ordinary_packet_word_frame y (set_locals ls(dec_clock y)) bs tx log msg fence first addr eq_refl Item)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz1cd4 Qz3 Qz16f1 Qz16f5 Qz46 Qze5 Qz941 Qz17 Qz1686 Qz31f Qz7e Qz2e76 Qz1684 Qz5 Qz100d Qz162.
Import Qz16ea.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem ordinary_tstore_packet_entry {F}(h y:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz7e.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->ordinary_journal_word h bs tx log msg fence first addr ->
ordinary_journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit (owns & base & len & R & Item & Floor & Cell).
pose proof(proj1 M)as C;pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->tstore_side ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S & _) Q;subst a;rewrite frame_slot_offset in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[function_body guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x1 & E1 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1 & G1 & D1 & B1 & C1 & _).
assert(C1':code x1=guest_table)by(rewrite C1;exact C).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2 & D2 & B2 & C2 & M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=guest_table)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3 & D3 & B3 & C3 & M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=guest_table)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(charge_call x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4 & D4 & B4 & C4 & L4 & M4).
assert(Cx4:code x4=guest_table)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v5 & Ev5 & _ & L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(u256_call x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6 & D6 & B6 & C6 & L6 & M6).
assert(Cx6:code x6=guest_table)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[nc E0 Hc| |exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
refine(arith_runtime2 h x7 bs tx msg fence first owns _ (w2n bs) R Tables Prefix (N.le_refl _) _ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top & _ & _ & _ & H & _ & Cap & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:tstore_side ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite (M6 a (proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a (Off 64 a ltac:(lia) Side)(Off 184 a ltac:(lia) Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia) Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia) Side)).
rewrite M1;reflexivity.
Qed.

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
Import Qzed7 Qz464 Qz21c2 Qz1d80 Qz1f11 Qz1d95 Qz1d98 Qz1d97 Qz3 Qz2e5e Qz2da Qz13d2 Qz13d6 Qz13ce Qz1b19 Qz1704 Qz16f5 Qz16ff Qz1bf Qze5 Qz1cb1 Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz45b Qz1bed Qz1017 Qz17 Qzdfe Qz13a3 Qz1bdc Qz90 Qz1b00 Qz2ff Qz7e Qzf17 Qz51 Qz2e76 Qz30c9 Qz2e67 Qz2e6a Qz30ca Qz30cb Qz1233 Qz1b90 Qzd6c Qz5 Qz67b Qz100d Qz1d Qz1b14 Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem ordinary_transient_packet_body {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=w2n rec ->executing_stack_state h ev rec ->
evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
w2n kb+32<=w2n bs ->
w2n kb+32<=w2n addr ->kept_class ev rec addr ->cellP h ev rec addr(memory h addr) ->
ordinary_journal_word h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Past Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Bounds:w2n kb+32<=w2n addr /\w2n addr+8<=scratchStart).
{ destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;lia. }
destruct Bounds as(AfterMsg & LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Current En Body Flow.
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(Words addr (or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Lo Addr)). }
pose proof(executing_stack_high_keys x z ev rec Fr Gap
(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body) High (proj1 Current))as Stack.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(ordinary_tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(ordinary_tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
End Qz346e.

Module Qz346f.
Import Qz3466 BBCopy Qz113c Qz1502 Qzdfe.
Import Qzd8a.
Import Qz18a0.
Import Qz3 Qzdb Qz1.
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
Import Qz242d Qz2480 Qz2ee2 Qz13d6 Qz13ce Qz436 Qz1bf Qze5 Qz1cb4 Qz1cb1 Qz22 Qz1192 Qz1bed Qz2ed3 Qz17 Qz946 Qz90 Qz2ff Qz2f0b Qz2ee1 Qz2f0a Qz60f Qz7e Qz51 Qz334c Qz2e67 Qz2e6a Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz2f8c Qz1d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3344 Qz3345 Qz3346 Qz30d3 Qzd6b Qzd68 Qzd62 Qz18a4 Qz189c Qz1830 Qz333a Qz2e8f Qz13e8 Qz13e9 Qz9ec Qz2640 Qzef9 Qz45b Qz18f8 Qz50 Qz13ce.

Import Qz345b Qz3436 Qz345f Qz33ab Qz1957.

Import Qz1f55 Qz13a3 Qz3467 Qz3468 Qz3060 Qz1cd2.


Import Qz1d6c Qz3469 Qz30fd.


Import Qz346e Qz341f Qz2e70 Qz3455 Qz12f9 Qz2f5 Qz1704 Qz16ff Qz1ba9 Qz1baa Qz2e5e Qz1a59 Qz1d97 Qzd6c Qz67b Qzd57 Qz18bb Qz1cb6 Qz16f5 Qz1017 Qz1b14 Qz3388.
Import Parameters.

Theorem ordinary_tstore_dispatch input ctxt s0 k lower (pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->creation_journal_names a log ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
state_frame a=state_frame pre ->caller_table_links pre ->banked_buffer_head start pre ->
eval a frame_opcode_fetch=Some(ValWord(n2w 93)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start M0 Site Bounds KeyGap Names Base Room Equal Links (ev & rec & tail & root & stack & X & Nest & _) Fetch Call Cut G Ga.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k a _ _ D Site (reached_root _ _))as(bs0 & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In 93 simple_ops)by(cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 93 _ _ (simple_route 93 Simple)(simple_fn 93 Simple) Fetch M Fr Gap Floor _ Call Cut Ga).
intros h y r At Frame Body Good Tick (Reg & Cold & Cache).
change(reached frame_dispatch_call a (function_body guestFn_op_tstore) h)in At.
change(evaluate(function_body guestFn_op_tstore,h)=(r,y))in Body.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(eq_trans Frame Equal)as E.
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof(executing_stack_data pre h ev rec (f_equal (@memory_globals _) E) X)as St.
assert(Gl:globals h=globals a)by exact(f_equal (@globals _ _) Frame).
assert(J:creation_journal_names h log)by(unfold creation_journal_names;rewrite Gl;exact Names).
rewrite <-Gl in Key,K0.
assert(Keep:forall more,runtime_tables_owning h bs tx msg fence first more ->
registered_heap y bs pl rows n bo arr tx log buf ws dir floor msg fence first more packet(w2n stop-w2n packet) /\startup_stack y ev rec).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations h bs tx msg fence first owns more (proj1 Reg) T)as All.
destruct(registered_tstore bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Base p l Q)) Room Bounds start h y ev rec kb r M0 Hit Fr Gap Key Lo Hi KeyGap J K0 Order
(proj1 St)(conj(conj All(proj2 Reg)) L) Body Good)as(((Rw & Cat) & _) & End).
exact(conj(conj(runtime_subset y bs tx msg fence first more wide Rw(fun p l H=>or_intror H)) Cat) End). }
destruct(Keep owns (proj1 Reg))as(R & End);split;[exact End|split;[exact R|]].
assert(Msg:runtime_message_tables h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)
by(exact(runtime_subset h bs tx msg fence first _ owns (proj1 Reg) (fun p len A=>Base p len(or_introl A)))).
pose proof(key_apart_actual h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Msg Apart))as Ready.
pose proof Bounds as(BL & LB & BA & AT & _).
pose proof(proj1 Order)as BK.
change(w2n hp<=scratchStart)in Top.
assert(W:forall addr,w2n kb+32<=w2n addr ->ordinary_journal_word h bs tx log msg fence first addr ->memory y addr=memory h addr).
{ intros addr Past Mode.
assert(Small:w2n addr+8<=scratchStart).
{ destruct Mode as(more & p & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound) & O & _ & Cell).
pose proof(proj2(proj2(Bound p len O)))as Limit;change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;lia. }
destruct(below_slot h ev rec addr Fr Gap St Small)as(Clear & _ & Live).
exact(proj2(proj2(ordinary_transient_packet_body h y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M0 Hit) Ready (proj1(proj1 St)) Fr Gap Key ltac:(lia) BL ltac:(lia)
(proj1 J)(proj2 J) K0 Order Floor St Body Good ltac:(lia) Past Clear Live Mode))). }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start h y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_op_tstore,h) (proj1(path_mapped _ _ _ _ M0 Hit)) eq_refl _ _ Body)
(fun more T=>proj1(proj1(Keep more T))) _ _ Cold Cache).
- intros more T p len addr O High Cell;pose proof(proj1 Cell).
apply W;[lia|exists more,p,len;split;[exact T|split;[exact O|split;[split;[right;lia|lia]|exact Cell]]]].
- intros world Name _ addr From To.
rewrite Gl in Name,Key.
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k a world kb D Site Name Key)).
apply W;[lia|exists owns,(n2w 88),(w2n bs+80-88);split;[exact(proj1 Reg)|split]].
+ apply Base;left;left;left;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz346f.

Module Qz3470.
Import Qzd8a.
Import Qz18a0.
Import Qz3 Qzdb Qz1.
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
Import Qz242d Qz2480 Qz2ee2 Qz13d6 Qz13ce Qz436 Qz1bf Qze5 Qz1cb4 Qz1cb1 Qz22 Qz1192 Qz1bed Qz2ed3 Qz17 Qz946 Qz90 Qz2ff Qz2f0b Qz2ee1 Qz2f0a Qz60f Qz7e Qz51 Qz334c Qz2e67 Qz2e6a Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz2f8c Qz1d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3344 Qz3345 Qz3346 Qz30d3 Qzd6b Qzd68 Qzd62 Qz18a4 Qz189c Qz1830 Qz333a Qz2e8f Qz13e8 Qz13e9 Qz9ec Qz2640 Qzef9 Qz45b Qz18f8 Qz50 Qz13ce.

Import Qz345b Qz3436 Qz345f Qz3388 Qz33ab Qz1957.

Import Qz1f55 Qz13a3 Qz3467 Qz3468 Qz3060 Qz1cd2.

Theorem ordinary_self_dispatch input ctxt s0 k lower (pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
under_output start frame_dispatch_call a ->mapped a ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n bo ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
banked_buffer_head start pre ->state_frame a=state_frame pre ->
caller_table_links pre ->(forall ev,active_child pre ev ->readable_target bs tx msg fence first pre ev) ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P (out & Init & Reach) M Nib Sponge Pl Bounds Key Base Room
(ev & rec & tail & root & stack & X & Nest & _) Equal Links Target Fetch Call Time G Ga.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 71 _ _ (simple_route 71 (or_introl eq_refl))(simple_fn 71 (or_introl eq_refl)) Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
assert(St:executing_stack_state h ev rec)by(change(executing_stack_state(state_frame h)ev rec);now rewrite E).
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof Bounds as(_ & _ & BA & End & _).
assert(K:w2n(block_key_address bs)+59<=w2n tx)by lia.
pose proof(receipt_lookup_indexes h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset h bs tx msg fence first _ owns (proj1(proj1 Gh))(fun p len R=>Base p len(or_introl R))) L K)as Ix.
destruct(ordinary_selfbalance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Base Room
input ctxt s0 k lower h y ev rec r D U P
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Nib Sponge Pl Bounds K St Fr Gap Ix
(readable_target_frame bs tx msg fence first pre h ev E (Target ev(proj1(proj1 X))))
(conj L Gh) Body Good Low)as(Stack & _ & Post).
exact(conj (proj1 Stack) Post).
Qed.
End Qz3470.

Module Qz3471.
Import Qz344a Qz3451 Qz3386 Qz1cb6.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qz1bf9 Qz18f8 Qz437 Qzd68 Qz436 Qz22 Qz17 Qz60f Qz67e Qz7e Qz2e8a Qz3452 Qz344e Qz30d3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz3453 Qz3454 Qz3256 Qz3255 Qz3254 Qz18a4 Qzf0b Qz67b Qz1 Qz1a59 Qz18bb.
Import Qz3 Qz189c.
Import Qz162 Qz4b Qz2ff.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz3455 Qz3437 Qz3388 Qz3456 Qz1cb6 Qz12f9 Qz2f5 Qz1a3 Qz50.
Import finite_map.
Import HostMemory.

Theorem ordinary_code_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->

under_output start (function_body guestFn_create_finish) en ->
reached Qz1d.entry_call start (function_body guestFn_create_finish) en ->w2n msg+176<=w2n packet ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop protected en.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Links Live.
destruct Live as(Reg & Cold & Cache).
assert(J:journal_code(function_body guestFn_create_finish))by(split;reflexivity).
pose proof(payment_code_publications input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (conj Reg Links))as(New & _).
split;[exact New|].
destruct(history_publication_heap input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Reg Links)as(Frame & Upper).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
refine(cache_after_reserved_writes start x y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)
Frame Upper _ Cold Cache).
intros world _ (Front & _ & _ & nib & K & Bound) a Lo Hi.
assert(Order:input_nibble_order start a).
{ intros q Q;rewrite K in Q;injection Q as <-;lia. }
destruct Target as(key & region & Address & Tgt & Size & Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(combine_runtime_regions x bs tx msg fence first protected region (proj1 Reg) Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide (n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:contained_word (n2w 88)(w2n bs+80-88) a).
{ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(history_hash_word _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start a M (declaration_base _ _ _ D) Root Prefix
(Base _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
(ex_intro _ _ (ex_intro _ _ (conj Prefix Cell))) _
x y hp len rv At (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables (proj2 Reg))Links)).
refine(ordinary_code_updates_low _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a
(path_mapped _ _ _ _ M Root) Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(ordinary_accounts_low input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia) Order).
Qed.
End Qz3471.

Module Qz3472.
Import Qz16f4.
Import Qzdb Qz12f9 Qz217c Qz2095 Qzd2f.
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

Import Qz13e8.
Import Qzd6b Qzdf9 Qzc2d Qz1502 Qz13e7 Qzd62 Qz14e9 Qz2f5 Qz1913 Qz18f8 Qz14e7 Qz1bf Qz99a Qz1703 Qz1baa Qz11fa Qz17 Qz2ff Qz1911 Qz7e Qz1a73 Qz18a4 Qz170c Qz1915 Qz1758 Qzdea Qzd6c Qz5 Qz67b Qz1d Qz9ec Qz6b7 Qzc6c Qz162 Qz1c57 Qz189c.
Open Scope N_scope.

Import Qz3388 Qz3386 Qz3385 Qz30e2 Qz20c9 Qz1f55 Qzf43 Qz60f Qz1cb6 Qz1a3 Qz50 Qz2a3 Qz1c6 Qzd8a Qz436 Qz4b Qz1 Qz31f.
Local Opaque evaluate guest_table guestAst.

(* Use only the initialized workspace and the heap interval. The sponge
   below it may be overwritten, and the cache arrays may have moved. *)
Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->
(forall world hp,witness_cache_after_workspaces start world ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3388.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub (BLg & LBo & BoArr & TxEnd & Low) Live (Reg & Cold & Cache).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).

pose proof Cache as(world & item & owner & size & _ & _ & _ & _ & Work & Place & CLive & _).
pose proof CLive as(h & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
pose proof Place as(lo & hi & _ & tab & _ & _ & _ & _ & Eq & Limit0 & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct(Frame world hp Work H Max)as(Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
destruct(packet_interval start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet owns world H Stop Al
(conj(N.le_refl _)Max) Dom Byte (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto))
Ws Name (fun a Bound End=>W a ltac:(lia) End) G Cold Cache)as(GroupT & ColdT & CacheT).
split;[split;[exact GroupT|]|exact(conj ColdT CacheT)].
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).

destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix IxName Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.


Lemma ordinary_memory_dispatch input ctxt s0 k head pre s t lower v bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->reached driver head frame_dispatch_call s ->
Qzf43.driver_prefix head pre ->lower+1<=clock pre ->state_frame s=state_frame pre ->
banked_buffer_head start pre ->driver_stack_placed s ->read_memory_code s v ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3388.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank Stack Kind Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M (reached_trans _ _ _ _ _ _ Root At) _ Call Sub Bounds R).
intros world hp (Front & _) H Lim.
destruct(payment_memory_interval input ctxt s0 k head pre s t lower v hp D M U P Root At Prefix Cut Eq Bank H Lim Stack Kind Fetch Call)as(_ & Keys & W).
split;[exact Keys|intros;apply W;lia].
Qed.

Lemma ordinary_arithmetic_dispatch input ctxt s0 k s t op bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3388.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M Site Stack Ar Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M Site _ Call Sub Bounds R).
intros world hp (_ & _ & (digits & Ptr & Bound) & _) H Lim.
assert(Dig:digit_workspace_before start world).
{ intros q Q;assert(q=digits) by exact(heap_fold _ digits q Ptr Q);subst q;exact Bound. }
destruct(arithmetic_interval input ctxt s0 k s t op world D M Site Ar Fetch Call Dig Stack)as(_ & Keys & _ & _ & W).
split;[exact Keys|intros;apply W;change(w2n hp<=scratchStart)in Lim;lia].
Qed.
End Qz3472.

Module Qz3473.
Import Qz21b1.
Import Qz13e7 Qz14e7.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.

Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Import Qz3268 Qz3265.
Import Qz1ccc Qz333d Qzd62 Qzd6b Qz16f4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz9fd Qz15ba Qz1cba Qz1eef Qz329b Qz3385 Qz20dc Qz1f40 Qz12ff Qz32c5 Qzc31.
Import Parameters.


Import Qz3443 Qz2c92 Qz1a59 Qz18bb.
Import Qz1914.

Import Qz1bae Qz2177 Qz301a Qz18f8 Qz1bf Qz3388 Qz1cb6 Qz2f5 Qz31f Qz1911 Qzc2d Qz1d.
Local Opaque evaluate guest_table.
Lemma ordinary_blockhash start (s t:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first (other:word 64->N->Prop) packet stop:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3388.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros M0 Site (ev & rec & Fr & Small & Space & Stack) Fetch Call Sub Geo Live ((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Small Space Stack Bs ltac:(lia) Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->runtime_tables_owning s bs tx msg fence first X ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)).
{ intros X Covered R.
exact(payment_ancestor_registered s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)
M (conj R Cat) (fun b len B=>Covered _ _ (Sub b len B)) Geo Keys Dom Byte W). }
split;[exact(Transfer other (fun _ _ O=>O) More)|].
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)
(proj1(Transfer _ (fun _ _ O=>or_introl O) Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply W;unfold outside_ancestor;lia. }
assert(New:live_cache t world item).
{ assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(cache_regions_frame s t hp hp world item Old (N.le_refl _) Ws Dom Byte _))))).
intros b len a Reg C;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold outside_ancestor;lia.
- pose proof(instance_span s hp item b len Ready Seg).
pose proof(Gap b len Seg);destruct Geo as(Bl & Lb & Ba & _).
apply W;unfold outside_ancestor;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz3473.

Module Qz3474.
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

Import Qz13e8.
Import Qzd6b Qzdf9 Qzc2d Qz1502 Qz13e7 Qzd62 Qz14e9 Qz2f5 Qz1913 Qz18f8 Qz14e7 Qz1bf Qz99a Qz1703 Qz1baa Qz11fa Qz17 Qz2ff Qz1911 Qz7e Qz1a73 Qz18a4 Qz170c Qz1915 Qz1758 Qzdea Qzd6c Qz5 Qz67b Qz1d Qz9ec Qz6b7 Qzc6c Qz162 Qz1c57 Qz189c.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Import Qz21b1.
Import Qz13e7 Qz14e7.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.

Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Import Qz3268 Qz3265.
Import Qz1ccc Qz333d Qzd62 Qzd6b Qz16f4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz9fd Qz15ba Qz1cba Qz1eef Qz329b Qz3385 Qz20dc Qz1f40 Qz12ff Qz32c5 Qzc31.
Import Parameters.


Import Qz3443 Qz2c92 Qz1a59 Qz18bb.
Import Qz1914.

Import Qz1bae Qz2177 Qz301a Qz18f8 Qz1bf Qz3388 Qz1cb6 Qz2f5 Qz31f Qz1911 Qzc2d Qz1d.
Local Opaque evaluate guest_table.

Import Qz2e70.
Theorem ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->
(forall hp,heap_ptr_at s hp ->w2n hp<=scratchStart ->driver_stack_placed s ->driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
driver_stack_placed s ->registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros D start M0 Site Frame Call Sub End (_ & _ & _ & TxEnd & Low) Reg Stack.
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

Lemma ordinary_tload input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first (other:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
w2n(block_key_address bs)+64<=w2n bo ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3388.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros D start M0 Site (ev & rec & Fr & Small & Space & Stack) Fetch Call Sub KeyBo Geo Live ((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.

pose proof Geo as(Bl & Lb & Ba & TxEnd & Floor).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;change(w2n bs<=scratchStart);lia).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fr Small Space Stack Key Sk ltac:(lia) ltac:(lia) Call)as(St1 & Keys & W).


pose proof Cache as(_ & _ & _ & _ & _ & World & _).
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k s world kb D Site World Key))as BeforeWorld.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->runtime_tables_owning s bs tx msg fence first X ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)).
{ intros X Covered R.

refine(ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)
D M0 Site _ Call (fun b len B=>Covered _ _ (Sub b len B)) ltac:(lia) Geo (conj R Cat)
(ex_intro _ ev (ex_intro _ rec (conj Fr(conj Small(conj Space Stack)))))).
intros top Top Bound _;split;[exists ev,rec;exact(conj Fr(conj Small(conj Space St1)))|split;[exact Keys|]].
intros a X0 Y Z;apply W;[unfold tload_keep;lia|lia]. }
split;[exact(Transfer other (fun _ _ O=>O) More)|].
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)
(proj1(Transfer _ (fun _ _ O=>or_introl O) Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply W;unfold tload_keep;lia. }
assert(New:live_cache t world item).
{ assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(cache_regions_frame s t hp hp world item Old (N.le_refl _) Ws Dom Byte _))))).
intros b len a Reg C;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold tload_keep;lia.
- pose proof(instance_span s hp item b len Ready Seg).
pose proof(Gap b len Seg).
apply W;unfold tload_keep;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz3474.

Module Qz3475.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b6 Qz2068 Qz21ae Qz3 Qz1 Qz1c1 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f55 Qz44e Qz13ce Qz1197 Qz2ce Qz2e8e Qz93e Qz454 Qz455 Qz1c1 Qz51 Qz2846.

Lemma bank_move_earlier_clock {F}(start pre x:state 64 F):
state_frame x=state_frame pre ->clock x<=clock pre ->
banked_buffer_head start pre ->banked_buffer_head start x.
Proof.
intros Same Time(ev & rec & tail & root & stack & Ex & Nested & Chain & Launch & Banks & Buf & fp & Ptr & Saved).
assert(M:memory x=memory pre)by exact(f_equal (@memory 64 F) Same).
assert(G:globals x=globals pre)by exact(f_equal (@globals 64 F) Same).
assert(MG:memory_globals x=memory_globals pre)by(unfold memory_globals;now rewrite M,G).
exists ev,rec,tail,root,stack;refine(conj(executing_stack_data pre x ev rec MG Ex)(conj Nested(conj _(conj _(conj _(conj(buffer_data_transfer pre x ev MG Buf)_)))))).
- refine(transport_spill_chain pre x ev rec _ (fun _=>True) Chain _ _);[intros f I i K;exact Logic.I|intros;now rewrite M].
- refine(transport_launch_chain start pre x root rec stack Launch Time _);unfold launch_cells;rewrite M;auto.
- now rewrite M.
- exists fp;now rewrite G,M.
Qed.

(* The payment history and the actual selection need not have identical
   clocks. Earlier loop visits are in the history. Later ones inherit
   the launch witnesses by decreasing the clock. *)
Lemma actual_payment_bank {F}(start head pre x:state 64 F) (L:state 64 F->Prop) lower:
live_history L head pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->lower+1<=clock u ->banked_buffer_head start u) ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
state_frame x=state_frame pre ->banked_buffer_head start x.
Proof.
intros Hist On Cut Heads Past Active Same.
destruct(N.le_ge_cases(clock x)(clock pre))as[Late|Early].
- exact(bank_move_earlier_clock start pre x Same Late(Heads pre Hist On Cut)).
- assert(Trace:forall u,live_history L head u ->layout_trace head (live_history L head) u).
{ intros u H;induction H;[constructor|eapply layout_next;eassumption]. }
exact(Heads x (trace_through head _ pre x (Trace pre Hist) Past Hist Early) Active ltac:(lia)).
Qed.

Lemma child_iteration_go {F}(x a ep b:state 64 F):
enters_loop frame_guard x=true ->0<clock b ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,a) ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->
evaluate(child_arm,ep)=(None,b) ->
enters_loop frame_guard (leave_local(dec_clock x)b(strlit "done"))=true.
Proof.
intros On Time Sel Epi Arm.
pose proof(keeps_local_sound(strlit "go") (frame_step_select,before_selection(dec_clock x)) ltac:(vm_compute;reflexivity) _ _ Sel (or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "go") (Qz455.epilogue_call,a) ltac:(vm_compute;reflexivity) _ _ Epi (or_introl eq_refl))as K2.
pose proof(keeps_local_sound(strlit "go") (child_arm,ep) ltac:(vm_compute;reflexivity) _ _ Arm (or_introl eq_refl))as K3.
set(y:=leave_local(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,leave_local;cbn [set_locals locals];rewrite res_var_lookup;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(set_var_key(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go") ltac:(discriminate)). }
assert(Guard:eval y frame_guard=eval x frame_guard)by(unfold frame_guard;cbn[eval];now rewrite G).
unfold enters_loop in *;rewrite Guard;destruct(eval x frame_guard)as[[[w]| | ]|];try discriminate.
apply Bool.andb_true_iff in On as(T & _);apply Bool.andb_true_iff;split;[exact T|].
apply Bool.negb_true_iff,N.eqb_neq;change(clock b<>0);lia.
Qed.
End Qz3475.

Module Qz3476.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b6 Qz2068 Qz21ae Qz3 Qz1 Qz1c1 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f55 Qz2e8e Qz2e8f Qz3475 Qz2846 Qz1c1 Qz454 Qz455 Qz206f Qz3081 Qz1d Qz1a3.
Import SourceSemantics Parameters.

Lemma actual_child_cleanup start (head mid ep b:state 64 HostMemory.HostMemory) L lower:
mapped head ->reached Qz1d.entry_call start driver head ->clean_residuals start lower ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->lower+1<=clock b ->
payment_origin L head mid lower ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->lower+1<=clock u ->banked_buffer_head start u) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
exists x z j,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,z) /\enters_loop frame_guard z=true /\
clock z=clock b /\state_frame b=state_frame z /\cleanup_step(dec_clock x)z j /\
state_frame mid=state_frame x /\evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) /\
banked_buffer_head start x /\receipt_saved_output x.
Proof.
intros M Root Clean Hit Done Run Time (pre & Prev & OnPre & Cut & Same & Hist) Heads Epi Arm.
destruct(reached_finish_selection head mid (proj1 M) Hit)as(x & Past & On & Sel).
set(z:=leave_local (dec_clock x)b(strlit "done")).
assert(Step:evaluate(frame_iteration,dec_clock x)=(None,z)).
{ unfold z.
change frame_iteration with (Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite (evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(frame_step_select,?st)]=>change(evaluate(frame_step_select,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite (proj2 (bool_decide_spec _) eq_refl);reflexivity.
}
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).

pose proof(finish_work (dec_clock x) z mid j (proj1(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))) Step W Sel Done)as Work.
pose proof Work as(mid' & u & n & Sel' & _ & Frame & _).
rewrite Sel in Sel';injection Sel' as <-.
change(state_frame mid=state_frame x)in Frame.
pose proof(actual_payment_bank start head pre x L lower Hist OnPre Cut Heads Past On (eq_trans(eq_sym Frame) Same))as Bank.
assert(Next:enters_loop frame_guard z=true)by exact(child_iteration_go x mid ep b On ltac:(lia) Sel Epi Arm).
pose proof(proj1(Clean head x z j Root Past On Step Next Work Time Bank))as Saved.
exists x,z,j;exact(conj Past(conj On(conj Step(conj Next(conj eq_refl(conj eq_refl
(conj Work(conj Frame(conj Sel(conj Bank Saved)))))))))).
Qed.
End Qz3476.

Module Qz3477.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b6 Qz2068 Qz21ae Qz3 Qz1 Qz1c1 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f55 Qz2e8e Qz2e8f Qz3475 Qz2846 Qz1c1 Qz454 Qz455 Qz206f Qz3081 Qz1d Qz1a3.
Import SourceSemantics Parameters.


Import Qz17d5 Qzf47 Qz34d Qz13ce Qz13be Qz1911 Qzef9 Qzd8a Qz204d Qz60f Qz3476.

Lemma unique_finish_entry {F}(s t u:state 64 F):
child_run child_invoke s Qz34d.finish_body t ->
child_run child_invoke s Qz34d.finish_body u ->t=u.
Proof.
intros A B;inversion A;subst;inversion B;subst;
match goal with
|H:Qz7e.entry_call s ?f ?args _ ?ls _,K:Qz7e.entry_call s ?f ?args _ ?ls' _ |- _ =>
destruct(entry_call_det s f args _ _ _ _ _ _ H K) as(_ & Eq & _);congruence
end.
Qed.

Lemma banked_stack_frame {F}(start y z:state 64 F):
banked_buffer_head start y ->state_frame y=state_frame z ->driver_stack_placed z.
Proof.
intros(ev & rec & tail & root & stack & (Start & _ & e & r & A & C & Fr & Lo & Hi & _) & _) Same.
pose proof Start as(A' & C' & _).
unfold active_child in A,A';rewrite A in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;refine(conj Fr(conj Lo(conj Hi _))).
change(startup_stack(state_frame z)e r);rewrite <-Same;exact Start.
Qed.
End Qz3477.

Module Qz3478.
Import Qz2ff9.
Import Qz1 Qzf4e Qz100d.
Import Qz2ffd Qz2ff8 Qz2ffc Qz2ffe Qz1a81 Qz21ec Qz1c51.
Import Qz3 Qz843 Qz2b2 Qzedb.
Import Qz4b Qz162 Qzed4 Qz1219 Qz13be Qz437.
Import Qz3081 Qz21c2 Qz30e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz1b12 Qz1c53 Qz21c2 Qz289c Qz2830 Qz2920 Qz284c Qz2922 Qz1f55 Qzdb Qz437 Qz13d2 Qz13cd Qz46 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2ff Qz1c41 Qz60f Qzef9 Qz7e Qz2ea4 Qz2ea6 Qz3048 Qz3045 Qz2ea3 Qz1b0a Qz1840 Qz1a3 Qz5 Qz1d Qz2db Qz162 Qz1b08.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz305f.
Import Qz3063.
Import Qz2ffa Qz100d Qz44f Qz1ea2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz1f55 Qzdb Qz455 Qz13d2 Qz34d Qzf47 Qz1c1 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qzd8a Qz39b Qz13c1 Qz45b Qz4be Qzf43 Qzf Qz2a3 Qz2c4 Qz1c41 Qz60f Qzef9 Qz7e Qz50 Qz2ea4 Qz2ea6 Qz306c Qz3049 Qz304b Qz2ea3 Qz1a3 Qz5 Qz1d Qz1217 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.


Import Qz1c54 Qz2c1 Qz2031 Qz4ac Qzef9 Qz44c Qz2ffa Qz204e Qz2ff7 Qz240e Qz204d Qz2032 Qz2049 Qz44d Qz46 Qz13c1 Qz2c4 Qzd91 Qz2048 Qz13ce Qzedb Qz1c51 Qz2cd Qz34d Qz113c Qz17 Qz1d.
Local Opaque evaluate guest_table.
(* Recover the facts constructed inside clean_bank_watch at the precise
   finish invocation, including the no-exception branch. *)
Lemma timed_history_actual_facts input ctxt s0 k cut head(x y:state 64 HostMemory.HostMemory) j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start (cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->saved_pair_words Qz1d.entry_call start(cut+1) ->
clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cleanup_step(dec_clock x)y j ->cut+1<=clock y ->
banked_buffer_head start x ->
exists mid ep en child rec parent prev rv z,
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) /\
evaluate(Qz455.epilogue_call,mid)=(None,ep) /\
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en /\
evaluate(Qz34d.finish_body,en)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z /\
finish_entry_facts en child rec parent prev /\gas_cell en parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Res H Pre On Run Ony Step Low Bx.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
set(lower:=cut+1)in *.
destruct Bx as(child & rec & tail & root & stack & Ex & N & Ch & L & Pk & PB & fp & Fm & Buf).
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

assert(Shared:forall r z,evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
finish_entry_facts en child rec parent prev /\finish_push_room en).
{ intros r z FRun Fl Lz.
destruct(CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz)as(Mg & CMg & IC).
exact(
let RC:=RcMake ep en r z Route Edge Ven FRun Lz in
let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in
let RF:=RfMake ep en r z Route Edge Ven FRun Lz in
let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in
let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in
let EF:=timed_finish_entry_from_start input ctxt s0 k lower head x en ep child rec parent prev _ (n2w 0) base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi
Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(room_from_facts en child rec parent prev EF Cr2)). }
destruct Out as[(rv & z & FRun & Fz & Cz)|(exn & z & Raised & _ & Ck)].
- exists mid,ep,en,child,rec,parent,prev,rv,z.
refine(conj Sel(conj Epi(conj Edge(conj FRun(conj Fz(conj(proj1(Shared _ _ FRun Logic.I ltac:(lia)))_)))))).
assert(Zero:gas_cell en parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite(parent_cell_kept(dec_clock x)en parent rec Hi Fp Rlo Rhi 216 ltac:(lia));exact R216. }
split;[exact Zero|];intros sn last Sn Fs Chd Last.
assert(ActEn:active_child en child)by(unfold active_child;rewrite(Keys(strlit "ev"))by(cbn;tauto);exact Ev).
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite Chd;exact ActEn).
assert(Addr:w2n(parent+n2w 216)%w=w2n parent+216)by exact(Qz1c51.frame_offset parent 216 Fp ltac:(lia)).
pose proof(f_equal (@memory _ _) Fs)as Mem;change(memory sn=memory en)in Mem.
destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[Create|Other].
+ assert(Llast:lower<=clock last)by(pose proof(lreach_tail_clock _ _ _ _ Sn _ _ _ _ FRun Last);lia).
destruct(creation_kept_from_heads input ctxt s0 k lower en sn last child rec D Layout Ven ActEn CurEn Rlo Fc
(lreach_reached _ _ _ _ Sn)Fs Child Create Last Llast)as(_ & Keep & _).
unfold gas_cell;rewrite(Keep (parent+n2w 216)%w ltac:(lia) ltac:(right;lia)),Mem;exact Zero.
+ rewrite(noncreation_finish_skip sn last Other Last);unfold gas_cell;rewrite Mem;exact Zero.
- exfalso;exact(finish_with_room_cannot_throw en z exn (path_mapped _ _ _ _ M Ven)
(proj2(Shared _ _ Raised eq_refl ltac:(lia))) Raised).
Qed.
End Qz3478.

Module Qz3479.
Import Qz3 Qz843 Qz2b2 Qzedb.
Import Qz4b Qz162 Qzed4 Qz1219 Qz13be Qz437.
Import Qz3081 Qz21c2 Qz30e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz1b12 Qz1c53 Qz21c2 Qz289c Qz2830 Qz2920 Qz284c Qz2922 Qz1f55 Qzdb Qz437 Qz13d2 Qz13cd Qz46 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2ff Qz1c41 Qz60f Qzef9 Qz7e Qz2ea4 Qz2ea6 Qz3048 Qz3045 Qz2ea3 Qz1b0a Qz1840 Qz1a3 Qz5 Qz1d Qz2db Qz162 Qz1b08.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz305f.
Import Qz3063.
Import Qz2ffa Qz100d Qz44f Qz1ea2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz1f55 Qzdb Qz455 Qz13d2 Qz34d Qzf47 Qz1c1 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qzd8a Qz39b Qz13c1 Qz45b Qz4be Qzf43 Qzf Qz2a3 Qz2c4 Qz1c41 Qz60f Qzef9 Qz7e Qz50 Qz2ea4 Qz2ea6 Qz306c Qz3049 Qz304b Qz2ea3 Qz1a3 Qz5 Qz1d Qz1217 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.


Import Qz1c54 Qz2c1 Qz2031 Qz4ac Qzef9 Qz44c Qz2ffa Qz204e Qz2ff7 Qz240e Qz204d Qz2032 Qz2049 Qz44d Qz46 Qz13c1 Qz2c4 Qzd91 Qz2048 Qz13ce Qzedb Qz1c51 Qz2cd Qz34d Qz113c Qz17 Qz1d.
Local Opaque evaluate guest_table.
(* Recover the facts constructed inside clean_bank_watch at the precise
   finish invocation, including the no-exception branch. *)
End Qz3479.

Module Qz347a.
Import Qz2ffd Qz2ff8 Qz2ffc Qz2ffe Qz1a81 Qz21ec Qz1c51.
Import Qz3478 Qz44f Qz100d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b6 Qz2068 Qz21ae Qz3 Qz1 Qz1c1 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f55 Qz2e8e Qz2e8f Qz3475 Qz2846 Qz1c1 Qz454 Qz455 Qz206f Qz3081 Qz1d Qz1a3.
Import SourceSemantics Parameters.


Import Qz17d5 Qzf47 Qz34d Qz13ce Qz13be Qz1911 Qzef9 Qzd8a Qz204d Qz60f Qz3476.


Import Qz3479 Qz3477 Qzdb Qz45b.
Lemma timed_history_finish_stack input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory) r L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->saved_pair_words Qz1d.entry_call start(cut+1) ->
clean_residuals start cut ->mapped head ->reached Qz1d.entry_call start driver head ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->cut+1<=clock b ->
payment_origin L head mid cut ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->cut+1<=clock u ->banked_buffer_head start u) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
evaluate(Qz34d.finish_body,en)=(r,z) ->
driver_stack_placed z /\exists child rec parent prev,
finish_entry_facts en child rec parent prev /\gas_cell en parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body.
destruct(actual_child_cleanup start head mid ep b L cut M Root Clean Hit Done Run Time Origin Heads Epi Arm)
as(x & y & j & Past & On & Iter & Next & Tick & Same & Work & Frame & Sel & Bank & Saved).
assert(Low:cut+1<=clock y)by lia.
destruct(timed_history_actual_facts input ctxt s0 k cut head x y j D Layout U P Clean Root Past On Iter Next Work Low Bank)
as(mid' & ep' & en' & child & rec & parent & prev & rv & z' & Sel' & Epi' & Edge' & Ret & Exit & Facts).
rewrite Sel in Sel';injection Sel' as <-.
rewrite Epi in Epi';injection Epi' as <-.
pose proof(unique_finish_entry _ _ _ Edge Edge')as Eq;subst en'.
rewrite Body in Ret;injection Ret as _ <-.
split;[|exists child,rec,parent,prev;exact Facts].
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(cost & W).
pose proof(finish_work (dec_clock x) y mid cost (proj1(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))) Iter W Sel Done)as CleanStep.
exact(banked_stack_frame start y z
(timed_clean_pop input ctxt s0 k cut D Layout U P Clean head x y cost Root Past On Iter Next Low Bank W CleanStep) Exit).
Qed.
End Qz347a.

Module Qz347b.
Import Qz347a Qz1a81.
Import Qz343c Qz3271.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b6 Qz2068 Qz21ae Qz3 Qz1 Qz1c1 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f55 Qz2e8e Qz2e8f Qz3475 Qz2846 Qz1c1 Qz454 Qz455 Qz206f Qz3081 Qz1d Qz1a3.
Import SourceSemantics Parameters.


Import Qz17d5 Qzf47 Qz34d Qz13ce Qz13be Qz1911 Qzef9 Qzd8a Qz204d Qz60f Qz3476.


Import Qz3479 Qz3477 Qzdb Qz45b.
Lemma timed_ordinary_finish_stack input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory) r L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->saved_pair_words Qz1d.entry_call start(cut+1) ->
clean_residuals start cut ->mapped head ->reached Qz1d.entry_call start driver head ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->cut+1<=clock b ->
payment_origin L head mid cut ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->cut+1<=clock u ->banked_buffer_head start u) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
evaluate(Qz34d.finish_body,en)=(r,z) ->
reached frame_finish_select mid child_arm ep ->reached child_arm ep Qz34d.finish_body en ->cut+1<=clock z ->
driver_stack_placed z /\exists child rec parent prev,ordinary_parent_layout en child rec parent prev.

Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body Path Visit End.
exact(timed_history_finish_stack input ctxt s0 k cut head mid ep b en z r L D Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body).
Qed.
End Qz347b.

Module Qz347c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b6 Qz2068 Qz21ae Qz3 Qz1 Qz1c1 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f55 Qz44e Qz13ce Qz1197 Qz2ce Qz2e8e Qz93e Qz454 Qz455 Qz1c1 Qz51 Qz2846.


Import Qz9d3 Qz342c.
Lemma returning_child_clock {F}(head mid ep b last:state 64 F) rv:
mapped head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head frame_finish_select mid ->evaluate(frame_finish_select,mid)=(None,b) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
clock last+1<=clock b.
Proof.
intros M Driver Hit Run Epi Arm.
destruct(reached_finish_selection head mid (proj1 M) Hit)as(x & Past & On & Sel).
set(z:=leave_local (dec_clock x)b(strlit "done")).
assert(Step:evaluate(frame_iteration,dec_clock x)=(None,z)).
{ unfold z.
change frame_iteration with (Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite (evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(frame_step_select,?st)]=>change(evaluate(frame_step_select,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite (proj2 (bool_decide_spec _) eq_refl);reflexivity.
}
pose proof(keeps_local_sound(strlit "go") (frame_step_select,before_selection(dec_clock x)) ltac:(vm_compute;reflexivity) _ _ Sel (or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "go") (Qz455.epilogue_call,mid) ltac:(vm_compute;reflexivity) _ _ Epi (or_introl eq_refl))as K2.
pose proof(keeps_local_sound(strlit "go") (child_arm,ep) ltac:(vm_compute;reflexivity) _ _ Arm (or_introl eq_refl))as K3.

assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,leave_local;cbn [set_locals locals];rewrite res_var_lookup;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(set_var_key(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go") ltac:(discriminate)). }
assert(Guard:eval z frame_guard=eval x frame_guard)by(unfold frame_guard;cbn[eval];now rewrite G).

destruct(frame_loop_enter _ On)as(w & Test & NZ & Cl).
assert(Path:reached driver head frame_loop z).
{ eapply reached_child;[exact(buffer_prefix_reached head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step (or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(frame_loop,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold frame_loop;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(reached_timeout_propagates _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(inner_exit_after_outer _ _ _ _ Next)as Bound.
destruct(evaluate(frame_iteration,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
change(clock last+1<=clock z);lia.
Qed.
End Qz347c.

Module Qz347d.
Import Qz3431 Qz18f8 Qzd62 Qzd6b Qzd68.
Import Qz343b Qz343c Qz204d.
Import Qz31f.
Import Qz1 Qz5.
Import Qz1bf Qz1c5 Qz7e Qz2ff.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.
Import Qz455 Qz1a83 Qz1972 Qz44c Qz454 Qz456 Qz342e Qz4d0 Qz2d9a.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import Qz18a0 Qz454 Qz3 Qz2049 Qz2df Qzef8 Qz34d Qz45b Qz17 Qz2ff Qz3c Qz1911 Qz7e Qz50 Qz2e8f Qz3020 Qz13e8 Qz18a4 Qz18a9 Qz5 Qz458 Qz8c Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz337e.
Import Qz3436 Qz34d Qze5 Qzd8a Qz2f0.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_cached_catch (s t:S):
mapped s ->evaluate(child_catch,s)=(None,t) ->G s ->driver_stack_placed s ->G t.
Proof.
intros Ms Run Gs (ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact Ms.
destruct(move s en eq_refl Gs)as(Re & Cold & Cache).
apply(move u (set_locals(locals s)u) eq_refl).
destruct(exception_catalog_footprint en u ev rec err rv Me Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en u hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+ refine(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(packet_cache_open start en u hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (exception_fn,en) (proj1 Me) eq_refl _ _ Body) Cold Cache).
Qed.

Definition ordinary_finish_body (ep:S):=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->G z /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed z).

Definition ordinary_finish_sites (ep:S):=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
((exists kid rec parent prev,ordinary_parent_layout en kid rec parent prev /\
ordinary_row_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) \/
( empty_word en /\
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en)) /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed z).

Lemma ordinary_body_from_sites (ep:S):
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped ep ->ordinary_finish_sites ep ->ordinary_finish_body ep.
Proof.
intros Base Bounds M Sites en r z Hit Edge Eq Run Flow Cut Ge.
destruct(Sites en r z Hit Edge Eq Run Flow Cut Ge)as(Site & Raised).
split;[|exact Raised].
pose proof(path_mapped _ _ _ _ M Hit)as Men.
assert(Ready:empty_word en /\
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en).
{ destruct Site as[(kid & rec & parent & prev & Layout & Rows)|Direct];[|exact Direct].
pose proof Layout as((rd & cp & hp & ew & base & sp & cap & fp & _ & _ & Ac & Cur & Par & _ & Fc & Fp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ew & _) & _).
split;[exists ew;exact Ew|split].
- exists kid,rec,parent;auto.
- exact(ordinary_writers_from_rows start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en kid rec parent prev Base Bounds Room Layout Rows). }
destruct Ready as(Empty & Frames & Calls).
exact(ordinary_finish_effects start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en z r Men Empty Frames
(ordinary_writers_from_heavy start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en Men Empty Frames Calls) Run Flow Cut Ge).
Qed.
Lemma ordinary_child_arm ep t:
mapped ep ->evaluate(child_arm,ep)=(None,t) ->lower<=clock t ->
G ep ->ordinary_finish_body ep ->G t.
Proof.
intros M Arm Cut Gp Body.
destruct(step_decl_path _ _ _ _ _ _ _ _ (reached_root child_arm ep) Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(normal_finish_invocation_timed _ _ _ _ (proj1 (path_mapped _ _ _ _ M Invoke)) Invoke Run)as(en & Here & Edge & Entry & Out).
change(state_frame en=state_frame ep)in Entry.
assert(Ge:G en).
{ exact(move ep en Entry Gp). }
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(move z (leave_local ep u(strlit "err2")) Exit (proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia) Ge))).
- apply(move last (leave_local ep u(strlit "err2")) End).
destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia) Ge)as(Gz & Stack).
exact(ordinary_cached_catch h last (path_mapped _ _ _ _ M Caught) Hand
(move z h H Gz) (registered_stack_frame z h H (Stack exn eq_refl))).
Qed.
End Driver.
End Qz347d.

Module Qz347e.
Import Qz1a81 Qz347b.

Import Qz343c Qz3271.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b6 Qz2068 Qz21ae Qz3 Qz1 Qz1c1 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f55 Qz2e8e Qz2e8f Qz3475 Qz2846 Qz1c1 Qz454 Qz455 Qz206f Qz3081 Qz1d Qz1a3.
Import SourceSemantics Parameters.


Import Qz17d5 Qzf47 Qz34d Qz13ce Qz13be Qz1911 Qzef9 Qzd8a Qz204d Qz60f Qz3476.


Import Qz3479 Qz3477 Qzdb Qz45b.

Import Qz347c Qz347d Qz3388 Qz9d3.
Section Driver.
Variables (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma ordinary_returning_sites input ctxt s0 k cut head(mid ep b last:state 64 HostMemory.HostMemory) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->saved_pair_words Qz1d.entry_call start(cut+1) ->
clean_residuals start cut ->mapped head ->reached Qz1d.entry_call start driver head ->
evaluate(driver,head)=(Some(panSem.Return rv),last) ->cut<=clock last ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->payment_origin (G start) head mid cut ->
(forall u,live_history (G start) head u ->enters_loop frame_guard u=true ->cut+1<=clock u ->banked_buffer_head start u) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
reached frame_finish_select mid child_arm ep ->
(forall en r z,reached child_arm ep Qz34d.finish_body en ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
state_frame en=state_frame ep ->evaluate(Qz34d.finish_body,en)=(r,z) ->
finish_or_error r ->cut+1<=clock z ->G start en ->driver_stack_placed z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_row_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) ->
ordinary_finish_sites start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep.
Proof.
intros D start Layout U P Clean M Root Driver Time Hit Done Run Origin Heads Epi Arm Path Rows en r z Visit Edge Frame Body Exit Low Live.
pose proof(returning_child_clock head mid ep b last rv M Driver Hit Run Epi Arm)as Extra.
pose proof(inner_exit_after_outer _ _ _ _ Visit)as End;rewrite Arm,Body in End;cbn[snd]in End.
destruct(timed_ordinary_finish_stack input ctxt s0 k cut head mid ep b en z r (G start) D Layout U P Clean M Root Hit Done Run
ltac:(lia) Origin Heads Epi Arm Edge Body Path Visit ltac:(lia))as(Stack & child & rec & parent & prev & Facts).
split;[left|intros;exact Stack].
exists child,rec,parent,prev;split;[exact Facts|exact(Rows en r z Visit Edge Frame Body Exit ltac:(lia) Live Stack child rec parent prev Facts)].
Qed.
End Driver.
End Qz347e.

Module Qz347f.
Import Qz346b Qz2ea6 Qz3313 Qz30fd Qz62f Qz437 Qz13c1 Qz3024 Qz3019.
Import Qz346c Qz30c3 Qz33ab.
Import Qz2ecf.
Import Qz342d Qz3414 Qz3001.
Import Qz3427 Qz13ce Qz2e83 Qze5.
Import Qz346d Qz2f8b Qz1502 Qz4b.
Import Qz346f.
Import Qz346a.
Import Qz3470 Qz242d.
Import Qz3471 Qz30d3 Qz1830 Qz436.
Import Qz1a3.
Import Qz3472 Qz3473 Qz3474 Qz2095 Qz2094 Qz20c9 BBCopy Qz1414 Qz9ec.
Import Qz3477.
Import Qz347e Qz343c Qz3238 Qz60f Qz1f55 Qz1c6 Qzf Qz45b Qz454.
Import SourceSemantics.
Import Qz3431 Qz18f8 Qzd62 Qzd6b Qzd68.
Import Qz342a Qz30ef.
Import Qz347d.
Import Qz31f.
Import Qz1 Qz5.
Import Qz1bf Qz1c5 Qz7e Qz2ff.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.
Import Qz455 Qz1a83 Qz1972 Qz44c Qz454 Qz456 Qz342e Qz4d0 Qz2d9a.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz18f8 Qzd68 Qz1735 Qz17bb Qz191e Qz17 Qz2ff Qz945 Qz31f Qz7e Qz2b72 Qz30fb Qz30f8 Qz30f9 Qz30e0 Qz1a7e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.
Import Qz342f Qz3428 Qz3430 Qz323a.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_inputs (s:S) :=
(forall u,live_history G s u ->enters_loop frame_guard u=true ->lower+1<=clock u ->banked_buffer_head start u) /\
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(forall q args x ls rt v z,reached Qz455.epilogue_call a q x ->
calls_here q(strlit "state_restore")args ->
Qz7e.entry_call x(strlit "state_restore")args (function_body guestFn_state_restore) ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(function_body guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
((caller_table_links a /\history_read_limit a dir (w2n tx) /\
exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) \/
(caller_table_links call /\history_read_limit call dir (w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,floored_live call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)))) /\
(forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
(forall en r z,reached child_arm ep Qz34d.finish_body en ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
state_frame en=state_frame ep ->evaluate(Qz34d.finish_body,en)=(r,z) ->
finish_or_error r ->lower+1<=clock z ->G en ->driver_stack_placed z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(fun _=>True) en))) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->driver_stack_placed a ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
payment_origin G s a lower ->G a ->
history_dispatch_edge G s a b lower ->
forall pre,Qzf43.driver_prefix s pre ->live_history G s pre ->enters_loop frame_guard pre=true ->
lower+1+1<=clock pre ->state_frame a=state_frame pre ->
(List.In(w2n op)packet_writers ->
ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
((w2n op=60 \/List.In(w2n op)log_bytes \/List.In(w2n op)packet_ranges) ->payment_meter pre)).

Lemma ordinary_cache_from_inputs (s:S) input ctxt s0 k last rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
under_output start driver s ->(forall p x,reached driver s p x ->creation_journal_names x log) ->
mapped start ->payment_seeds start lower ->reached Qz1d.entry_call start driver s ->
evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->
mapped s ->(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
w2n(block_key_address bs)+64<=w2n log ->w2n(block_key_address bs)+64<=w2n bo ->creation_journal_bounds bs tx log bo arr floor ->ordinary_cache_inputs s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds (Heads & Branches & Other).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & (_ & _ & DestructReady & _ & _ & StoreReady & _) & Launch & Layout & Clean).
assert(U1:unpaired_releases_from Qz1d.entry_call start (lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:saved_pair_words Qz1d.entry_call start (lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre & Past & On & Time & Same & Hist).
pose proof(banked_stack_frame start pre a (Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~priced_stack_at a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(read_arithmetic op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Ar Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) KeyBo Bounds Ga). }
pose proof(pending_read_byte a op NotAr Hash Temp NP)as Cases.
pose proof(returning_dispatch_time _ s a b lower Edge)as High.
pose proof Edge as(q & pc & Prefix & History & OnQ & Iter & Again & Extra & SameQ & Pc & NC).
assert(EqQ:state_frame a=state_frame q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry & Meter).
pose proof(fun H=>payment_dispatch_ranges _ a q (proj1 M0) Site EqQ (Meter H))as Metered.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q (eq_sym EqQ) Ga)as Pre.
pose proof PreData as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof(covered_incl q _ _ _ _ _ Incl Cover)as Covered.
pose proof(ordinary_account_entries _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _
Prefix Pre Active Query (proj1(proj1 Pre)) Covered)as(Self & Balance).
assert(AtLog:ordinary_log_entry (set_clock k s0) q bs tx msg fence first dir).
{ pose proof Active as(_ & (Full & Pack & Owner & _) & _).
pose proof(consumer_arenas _ q frame_loop lower M0 (Qz437.declaration_base guestAst _ s0 Decl) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached s q Prefix)) ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(covered_limit _ _ _ _ _ Covered) _)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain)))
(proj2(proj1(packet_owner_reserved _ q bs tx msg fence first Full Pack Owner)) ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links & Target).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out & Init & Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room (Heads q History OnQ TimeQ) EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out & Init & Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance (Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq))) IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl M0 Site Bounds KeyLog (Names _ _ At) Base Room EqQ (proj1 Self)
(Heads q History OnQ TimeQ) Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)log_bytes))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(block_key_address bs)).
{ pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
apply block_key_above_record;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower
M0 Site IsLog EqQ (Heads q History OnQ TimeQ) AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)launch_bytes).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(packet_switch_byte _ Writer _ NotLog _);[|tauto].
unfold stationary_writer;cbn[List.In];intuition congruence. }
pose proof(history_dispatch_ready _ s a b _ lower op 85 (store_memory (lower+1)) Root Heads StoreReady
Edge At Fetch NP Writer Body)as Writes.
pose proof(history_dispatch_ready _ s a b _ lower op 255 destruct_fields Root Heads DestructReady
Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out & Init & Head).
refine(ordinary_storage_dispatch input ctxt s0 k (lower+1) s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op
Decl M0 Site U1 P1 (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) Nib Sponge Pl Bounds KeyLog Base Room
Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(ordinary_launch_pins input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op
Decl Root U1 P1 Query Launch (fun p len R=>Base p len(or_introl R)) Prefix OnQ _ Pre Active Storage
Site Fetch Body NP Writer Byte (proj1(proj1 Pre)) Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _ (conj SameQ(conj Pc NC)))));lia. }
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(Metered(or_intror(or_intror Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 U P Root At Past Time Same (Heads pre Hist On Time) Stack Kind Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
intros a b At D E Cut Origin Ga.
destruct(Branches a b At D E Cut Origin Ga)as(Replay & Child).
split.
2:{ intros ep Epi Kind Path Arm Ge.
pose proof(Child ep Epi Kind Path Arm Ge)as Rows.
assert(Sites:ordinary_finish_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep).
{ subst start.
refine(ordinary_returning_sites bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower
s a ep b last rv Decl Layout U1 P1 Clean M Root Driver TimeLast At D E Origin Heads Epi Arm Path _).
intros en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve (set_clock k s0) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en
(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts) _).
intros call Reach _.
pose proof(reached_trans _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out & Init & Head).
pose proof Bounds as(BL & LB & BA & AT & AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P Nib Sponge Pl ltac:(lia) ltac:(lia) Base ltac:(lia) Bounds (Names _ _ Site)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head Site)))
(reached_trans _ _ _ _ _ _ Root Site) Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b (path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Arm Cut Ge
(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep
Base Bounds
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _ (done_epilogue_site a D) Hit))as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L & Lim & frames & Head)|Direct];[|exact Direct].
exact(ordinary_replay_at_entry a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.
End Qz347f.
