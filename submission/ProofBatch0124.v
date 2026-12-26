From Candidate Require Import ProofBatch0084 ProofBatch0094 ProofBatch0096 ProofBatch0107 ProofBatch0095 ProofBatch0099 ProofBatch0000 ProofBatch0034 ProofBatch0001 ProofBatch0062 ProofBatch0088 ProofBatch0045 ProofBatch0023 ProofBatch0042 ProofBatch0014 ProofBatch0005 ProofBatch0122 ProofBatch0123 ProofBatch0015 ProofBatch0054 ProofBatch0047 ProofBatch0076 ProofBatch0043 ProofBatch0101 ProofBatch0097 ProofBatch0079 ProofBatch0009 ProofBatch0083 ProofBatch0077 ProofBatch0004 ProofBatch0053 ProofBatch0080 ProofBatch0120 ProofBatch0118 ProofBatch0057 ProofBatch0013 ProofBatch0044 ProofBatch0058 ProofBatch0081 ProofBatch0100 ProofBatch0109 ProofBatch0066 ProofBatch0033 ProofBatch0082 ProofBatch0025 ProofBatch0035 ProofBatch0075 ProofBatch0022 ProofBatch0024 ProofBatch0018 ProofBatch0059 ProofBatch0027 ProofBatch0012 ProofBatch0089 ProofBatch0030 ProofBatch0036 ProofBatch0056 ProofBatch0026 ProofBatch0063 ProofBatch0046 ProofBatch0055 ProofBatch0041 ProofBatch0091 ProofBatch0108 ProofBatch0011 ProofBatch0006 ProofBatch0073 ProofBatch0020 ProofBatch0072 ProofBatch0092 ProofBatch0016 ProofBatch0019 ProofBatch0003 ProofBatch0103 ProofBatch0105 ProofBatch0110 ProofBatch0007 ProofBatch0121 ProofBatch0069 ProofBatch0098 ProofBatch0086 ProofBatch0037 ProofBatch0113 ProofBatch0074 ProofBatch0067 ProofBatch0051 ProofBatch0064 ProofBatch0061 ProofBatch0102 ProofBatch0093 ProofBatch0119 ProofBatch0090 ProofBatch0070 ProofBatch0038 ProofBatch0106 ProofBatch0021 ProofBatch0065 ProofBatch0049 ProofBatch0117 ProofBatch0060 ProofBatch0068 ProofBatch0078 ProofBatch0048 ProofBatch0050 ProofBatch0052 ProofBatch0071.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz3080.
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
Import Qz1cd0 Qz21ff Qz22cc Qz283c Qz2276 Qz2448 Qz223d Qz2465 Qzd Qzb Qz45e Qz26 Qz118c Qz1eda Qz11a8 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qza1 Qz2ffc Qz307e Qz307f Qz1e3 Qzd81 Qzf Qz1197 Qz15 Qza01 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma publication_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=function_body guestFn_get_account in
reached Qz15.entry_call start opt en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz3080.

Module Qz3081.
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
Import Qz22cc Qzd Qzb Qz45e Qz1eda Qz7ca Qz1d0 Qz3080 Qz3077 Qzd81 Qzf Qz15 Qza01 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition publication_getters {F}(start:state 64 F) lower:=
forall en t target rv bs pl rows n bo arr tx log builder msg fence first,
reached Qz15.entry_call start (function_body guestFn_get_account) en ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+59<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->has_word en(strlit "addr")target ->
(separated_block_account_key bs target \/created_key en bs tx msg fence first target) ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
publication_effect bs tx msg fence first en t.

Lemma getters_from_start input ctxt s0 k lower bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=bound ->publication_getters start bound.
Proof.
intros D start U P Le en t target rv bs pl rows n bo arr tx log builder msg fence first Root Floor Gap R Links Key New Run Time.
destruct(Qz3080.publication_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key New Run (N.le_trans _ _ _ Le Time))as(L & H & Pass & C).
refine(conj L(conj H(conj _(conj _ C)))).
- intros X G;exact(proj1(Pass X G)).
- intros X G;exact(proj2(Pass X G)).
Qed.
End Qz3081.

Module Qz3082.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz18b7 Qz80b Qz21ff Qz251d Qz2525 Qz1cd8 Qz2309 Qz1a70 Qz2466 Qz230a Qz1a72 Qz12c Qzd Qz1c13 Qzb Qz190f Qz96 Qzd6c Qz1e Qz2ef Qz1d0 Qz1a8a Qz1a91 Qz2e80 Qz2da4 Qz18d2 Qz18b8 Qzdf4 Qzd81 Qzf20 Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Import Qz2539 Qz22cc Qz1a8f Qz1eda.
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
End Qz3082.

Module Qz3083.
Import Qz848.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz80b Qz251d Qz2465 Qz12c Qzd Qzb Qz190f Qzd6c Qz1e Qz2ef Qz1d0 Qz3082 Qz3077 Qz18d2 Qzdf4 Qzd81 Qzf Qz819 Qzf8b Qz1a0 Qz18b3.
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
End Qz3083.

Module Qz3084.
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
Import Qz1b1d Qz21dd Qz247e Qz2483 Qz1a82 Qz293d Qz12c Qz96 Qz136 Qz1b20 Qz13b8 Qz1b1a Qz306a Qz3069 Qz432 Qz1ba7 Qz1b21 Qzf Qz1b1f Qz9b.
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
End Qz3084.

Module Qz3085.
Import Qz1a0.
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
Import Qz3075 Qz21dd Qz2482 Qz251e Qz2483 Qz1a70 Qz2521 Qz293d Qz12c Qzd Qzb Qz33d Qz96 Qz136 Qz1b23 Qzd9f Qz1e Qz1d0 Qza1 Qz1a8b Qz3084 Qz1ba7 Qz1b21 Qz1a68 Qzf Qz819 Qzdfe Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition publication_frame {F}(en mid:state 64 F) child message bs tx msg fence first (frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qz33d.finish_body en (function_body guestFn_set_code)x ->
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
End Qz3085.

Module Qz3086.
Import Qz307d.
Import Qz3078 Qz1a70.
Import Qz3081 Qz22cc Qz1eda Qza01.
Import Qz3083 Qz190f Qz2ef.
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
Import Qzd80 Qz80b Qz12c Qzd Qzb Qz33d Qz45e Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza14 Qz1ea9 Qz3085 Qz3077 Qz1ba7 Qz1e3 Qzd81 Qzf Qz819 Qz15 Qzdfe Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation root:=(function_body guestFn_set_code).

Lemma writers_publish {F}(start en mid z:state 64 F) result child message bs pl rows n bo arr tx log builder msg fence first frames:
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
reached Qz15.entry_call start Qz33d.finish_body en ->
evaluate(Qz33d.finish_body,en)=(result,z) ->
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
* exact(creation_journal_reached Qz33d.finish_body en _ i log (proj1 Me) ltac:(split;reflexivity)
(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Hit Site)) Names).
+ intros i j r Site Mi Step Ev.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li & _ & Pi & _).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r
(reached_trans _ _ _ _ _ _ Reach Path) Mi (Pi base(Pu base Rx)) Li _ Before ltac:(lia) Ev).
exact(creation_journal_reached Qz33d.finish_body en _ i log (proj1 Me) ltac:(split;reflexivity) Path Names). }
intros u v w tab desc hash Hit Mu ((Lu & _) & Hash) Q T K V Slot Body _.
refine(publication_code_effect x u v bs pl rows n bo arr tx log builder msg fence first tab hash desc w
Mu Rx Lu Hash Q Before ltac:(lia) _ Slot T K V Body).
exact(creation_journal_reached Qz33d.finish_body en _ u log (proj1 Me) ltac:(split;reflexivity)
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
End Qz3086.

Module Qz3087.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz477 Qz1e Qza0 Qz432 Qz1857 Qzf.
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
End Qz3087.

Module Qz3088.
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
Import Qz3072 Qz306a Qz3064 Qz1ba7 Qz1b21 Qzf.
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
End Qz3088.

Module Qz3089.
Import Qz1be5.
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
Import Qz2da Qz30f Qzf Qzd Qz1d0 Qz1dd Qz248 Qz1be4 Qz795 Qz1029 Qzd9f.

Import Qz37d Qzf5f Qz33d Qz18f.
Local Opaque evaluate guest_table.
Local Example finish_lexical_closure:
forallb(excluded_entry dispatch_finish_mark leaves_active)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false) leaves_active)(functions guestAst)=true /\
excludes_site(fun _=>false)leaves_active Qz33d.finish_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma finish_dispatch_lexical {F}(en s:state 64 F):
code en=guest_table ->reached Qz33d.finish_body en finish_dispatch s ->
lreach Qz33d.finish_body en finish_dispatch s.
Proof.
intros C At;destruct finish_lexical_closure as(M & G & R).
exact(reached_mark_is_lexical _ _ _ _ _ _ M G R C At eq_refl).
Qed.
End Qz3089.

Module Qz308a.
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
Import Qz1c6e Qz1a82 Qz1f71 Qz1ebd Qz12c Qzb Qz33d Qz18f Qz2d7 Qz96 Qz136 Qz36a Qzd9f Qz3c6 Qz1e Qz497 Qz4a4 Qzef0 Qz49c Qz1c6b Qzf0e Qz1d0 Qza0 Qz3089 Qzf Qz1029 Qz352 Qz11ad Qz122d Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition message_support {F}(en:state 64 F) child parent:=
rollback_ready en child /\
(forall ds a,lreach Qz33d.finish_body en finish_dispatch ds ->memory ds=memory en ->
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
mapped en ->mapped s ->reached Qz33d.finish_body en finish_dispatch s ->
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
End Qz308a.

Module Qz308b.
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
Import Qz3084 Qz2947 Qz2948 Qz12c Qz136 Qz1b20 Qz497 Qzef0 Qz1c6b Qza0 Qz3088 Qz308a Qz3072 Qz306a Qz3071 Qz980 Qz1b21 Qzf Qz352.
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
End Qz308b.

Module Qz308c.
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
Import Qzd80 Qz18b7 Qz1a70 Qz2476 Qz497 Qz11e9 Qz2ec8 Qza0 Qz307e Qzd81 Qzf Qza01 Qz848 Qz1a0 Qze32 Qz18b3.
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
End Qz308c.

Module Qz308d.
Import Qz9b.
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
Import Qz2344 Qz1a70 Qz2947 Qz2948 Qz12c Qz136 Qz1b20 Qzd9f Qz1e Qz1c6b Qzf0e Qz306d Qz306e Qz306f Qz3069 Qz306c Qz980 Qz1b21 Qzf Qz352 Qz2343 Qz1a0.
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
End Qz308d.

Module Qz308e.
Import Qz96 Qz12c.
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
Import Qz1a70 Qz1f6b Qz294c Qz2319 Qz4a2 Qzb Qz1223 Qz4a5 Qz2d9 Qz2d7 Qz136 Qz1b20 Qz120e Qz1212 Qz1e Qz4a4 Qz1c6b Qz308d Qz3070 Qz306f Qz3069 Qz1ba7 Qz1b21 Qzf Qz819 Qz1aef Qz2343 Qz1a0 Qz9b.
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
End Qz308e.

Module Qz308f.
Import Qz1029.
Import Qz37d.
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
Import Qz12c Qzb Qz1a86 Qz477 Qz33d Qz18f Qzda6 Qz18e Qz314 Qz497 Qz1d0 Qza0 Qz769 Qzf.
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
pose proof(Qz1029.lr0 finish_body s) as Path.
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
exact(read_cell_word _ _ _ _ (Qzb.increment_eval ps _ _ (n2w 8) Rm) Read) end. }
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold has_word;cbn[set_kvar set_global set_globals locals];
lazymatch goal with |- FLOOKUP _ ?key = _ =>
rewrite(frame_slot_sound key creation_finish_prefix eq_refl _ _ _ Pre I) end;
unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz308f.

Module Qz3090.
Import Qz1029.
Import Qz769 Qz206e.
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
Import Qz308f Qz12c Qzb Qz13db Qz477 Qz33d Qz18f Qz18e Qzd9f Qz1e Qz497 Qz2ef Qz1d0 Qza0 Qzf.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_switch_run {F}(en s:state 64 F) child rec parent prev (kind:word 64) message:=
(kind<>n2w 2 /\state_frame s=state_frame(switch_parent en parent prev) /\
has_word s(strlit "out_start")(load_table(memory en)rec 72) /\
has_word s(strlit "out_size")(load_table(memory en)rec 80)) \/
(kind=n2w 2 /\exists sn mid,
lreach Qz33d.finish_body en creation_finish_prefix sn /\state_frame sn=state_frame en /\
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
evaluate(Qz33d.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
exists s last,reached Qz33d.finish_body en finish_dispatch s /\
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
End Qz3090.

Module Qz3091.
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
Import Qz21dd Qz1a70 Qz2476 Qz1b0d Qz12c Qz1b14 Qz497 Qz1b17 Qza0 Qz3069 Qz432 Qz1b21 Qzf.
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
End Qz3091.

Module Qz3092.
Import Qz308b.
Import Qz308c.
Import Qz3072.
Import Qz352.
Import Qz2947 Qz2948.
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
Import Qz1b29 Qz21dd Qz1f6b Qz1ebd Qzf1f Qz12c Qzb Qz4a5 Qz136 Qz1b20 Qzd9f Qz1e Qz497 Qz4a4 Qz11e9 Qzef0 Qz49c Qza0 Qz3070 Qz308a Qz306a Qz308e Qz3071 Qz3069 Qz3090 Qz3091 Qz980 Qz1ba7 Qz1b21 Qzf20 Qzf.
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
End Qz3092.

Module Qz3093.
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
Import Qz258 Qz2d9 Qz96 Qz136 Qz2da Qz256 Qzd9f Qz1e Qz1d0 Qz306c Qz196e Qzf Qz1207 Qz255.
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
End Qz3093.

Module Qz3094.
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
Import Qz289b Qz12c Qz4a2 Qz257 Qzb Qz4a5 Qz37d Qz33d Qz18f Qz2d9 Qz2d7 Qz136 Qzd9f Qz49a Qz1e Qz4a4 Qz49c Qz1d0 Qza0 Qz306b Qz3093 Qz306c Qzf Qz499 Qz1207 Qz171.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Only the selected accounting arm needs a packet-specific argument.
   The optional output copy and release use the same tail as the catch. *)
Theorem pop_dispatch_arm (en s last:S) result parent prev kind child empty:
mapped s ->active_child s parent ->
has_word s(strlit "kind")kind ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
reached Qz33d.finish_body en finish_dispatch s ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(kind<>n2w 2 ->forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)) ->
exists p x v o,state_frame x=state_frame s /\has_word x(strlit "child")child /\
((kind=n2w 2 /\((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result))) \/
(kind<>n2w 2 /\x=s /\(p=failed_message_arm \/p=returned_message_arm))) /\
reached Qz33d.finish_body en p x /\evaluate(p,x)=(o,v) /\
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
- destruct(creation_arm_at Qz33d.finish_body en s t child empty r At K Child Empty Run Flow)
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
exists p,(p=failed_message_arm \/p=returned_message_arm) /\reached Qz33d.finish_body en p s /\evaluate(p,s)=(o,u)).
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
End Qz3094.

Module Qz3095.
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
Import Qz1a82 Qz1f71 Qz12c Qz257 Qzb Qz37d Qz96 Qz136 Qz36a Qzd9f Qz314 Qz3c6 Qz1e Qz497 Qz4a4 Qz49c Qza0 Qz769 Qz1c6c Qzf Qz1207 Qz352 Qz11ad Qz122d Qz9b.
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
End Qz3095.

Module Qz3096.
Import Qz1029.
Import Qz3084 Qz3087 Qz1b21 Qz819 Qz21dd Qz18b3.
Import Qz308b Qz1ebd Qz477.
Import Qz308c Qzf1f Qz497.
Import Qz3072.
Import Qz980 Qz2947 Qz1b20.
Import Qz3092.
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
Import Qz1c6d Qz12c Qzb Qz4a5 Qz33d Qz18f Qz18e Qz136 Qz36a Qzd9f Qz1e Qz4a4 Qz49c Qz2ef Qz1d0 Qza0 Qz306b Qz3094 Qz308a Qz3095 Qz3069 Qz3090 Qz306c Qzf Qz1207.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_account_sites {F}(en z:state 64 F) child rec parent prev rest bs tx msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz33d.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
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
evaluate(Qz33d.finish_body,en)=(Some result,z) ->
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
(forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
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
End Qz3096.

Module Qz3097.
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
Import Qz247f Qz2480 Qz2483 Qzf1f Qz12c Qz96 Qz136 Qz1a8b Qz1a68 Qzf20 Qzf Qz819 Qz1a0 Qz18b3.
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
End Qz3097.

Module Qz3098.
Import Qz1a96 Qzf1f.
Import Qzc4 Qz12c Qz2ea0 Qzd9f.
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
Import Qz18b7 Qz193b Qz1a94 Qz1a70 Qz1a82 Qzd77 Qz47d Qzb Qz190f Qz174c Qz1749 Qz174a Qz136 Qz36a Qz281 Qz1e Qz1c5b Qza0 Qz1a95 Qz2ec5 Qz306a Qz3069 Qz1b21 Qz169b Qzf Qz1a0 Qz18b3.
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
evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->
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
destruct(Groups b len extra Lo Size Bound (Qz193b.group_frame x e _ _ _ _ Xe Gr))as(G & Keep).
split;[exact G|intros q Q;rewrite(Keep q Q);now rewrite(f_equal memory Xe:memory e=memory x)].
* intros p r Old b len Part.
destruct Live as(rn & prior & L & R).
destruct Own as(owns & Rt & Seg).
exact(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn (ex_intro _ L R)) Rt
(Seg child rec _ C p r (or_intror Old) b len (or_introl Part)) (Sep p r Old b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad)).
Qed.
End Qz3098.

Module Qz3099.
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
Import Qz18b7 Qz2206 Qz193b Qz1a94 Qz1a70 Qz1a82 Qz293d Qzd77 Qzf1f Qz12c Qzb Qz190f Qz477 Qz174a Qz1935 Qz136 Qz281 Qz1e Qza0 Qz1a95 Qz3098 Qz1a96 Qz1ba7 Qz1b21 Qz169b Qzf Qz1a0 Qz18b3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qzf20 Qz819.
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
rewrite(proj2(Groups b len _ Base Size Bound (Qz193b.group_frame x e _ _ _ _ Xe G)) q Cell).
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
End Qz3099.

Module Qz309a.
Import Qz9b.
Import Qz96 Qz247f.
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
Import Qz247f Qz247e Qz1a94 Qz2480 Qz2483 Qz1a70 Qz293d Qzd77 Qzf1f Qz12c Qzd Qzb Qz1a86 Qz190f Qz247d Qz4a9 Qz4a3 Qz174a Qz136 Qzd9f Qz314 Qz281 Qz1e Qza0 Qz3084 Qz3097 Qz3099 Qz1ba7 Qz1b21 Qz169b Qzf Qz18b3.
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
End Qz309a.

Module Qz309b.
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
Import Qz247f Qz1a94 Qz12c Qz190f Qz174a Qz96 Qz136 Qzd8d Qz1a68 Qzf Qza12 Qz1a0.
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
End Qz309b.

Module Qz309c.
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
Import Qz21dd Qz1a94 Qzd77 Qzf1f Qz12c Qzb Qz190f Qz477 Qz33d Qz174a Qz18e Qz136 Qz36a Qz281 Qz1e Qz1c6b Qza0 Qz3096 Qz3084 Qz3099 Qz1ba7 Qz1b21 Qz169b Qzf Qz819 Qz1029 Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_creation_sites {F}(en z:state 64 F) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz33d.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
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
End Qz309c.

Module Qz309d.
Import Qz2ea4.
Import Qz307d.
Import Qz3081 Qza01.
Import SourceSemantics Parameters.
Import Qz3086 Qz15 Qz45e Qzd81.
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
Import Qz247f Qz2481 Qz2482 Qz247e Qz1a94 Qzd77 Qzf1f Qz12c Qzd Qzb Qz1a86 Qz190f Qz4a9 Qz477 Qz33d Qz174a Qz18e Qz136 Qz36a Qz281 Qz1e Qz1d0 Qza0 Qz3096 Qz309a Qz3085 Qz309b Qz309c Qz1ba7 Qz1b21 Qz169b Qzf Qz1029 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_publication_sites {F}(en z:state 64 F) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz33d.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid rec 8=panSem.Word prev ->
(gas_cell en child 160=panSem.Word(n2w 0) ->

(forall d done err h last,
reached Qz33d.finish_body en (function_body guestFn_create_finish)d ->
has_word d(strlit "child")child ->has_word d(strlit "msg")message ->state_frame d=state_frame en ->
evaluate(function_body guestFn_create_finish,d)=(Some(Exception(strlit "EvmErr")(ValWord err)),done) ->
reached Qz33d.finish_body en create_exception_handler h ->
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
reached Qz15.entry_call start Qz33d.finish_body en ->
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
destruct(deposit_frames Qz33d.finish_body en sn mid child message (lreach_reached _ _ _ _ Path)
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
End Qz309d.

Module Qz309e.
Import Qz3017 Qz301b Qz1a98 Qz1f71.
Import Qz307d.
Import Qz3081.
Import Qz3019 Qz1029 Qz477 Qz1ebd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz208a Qz1f71 Qz12c Qz47d Qz13e7 Qz33d Qzf5c Qz202 Qz274 Qz206 Qz207 Qz136 Qz1b20 Qz36a Qzd9f Qz3c6 Qz13d6 Qz483 Qz351 Qzf58 Qz70 Qz2c4 Qz2df Qz1c5b Qz7ca Qzf0e Qz1d0 Qza0 Qz2ec3 Qz2ec5 Qz308a Qz3067 Qz3069 Qz2ec2 Qz1e3 Qzf Qz15 Qz122d Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition timed_exit_support {F}(start x y:state 64 F):=
forall child rec parent prev,
active_child x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->gas_cell x rec 8=panSem.Word prev ->frame_record child ->
forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en ->
reached frame_iteration(dec_clock x)Qz33d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->clock y<=clock z ->
active_child en child ->reached Qz15.entry_call start Qz33d.finish_body en /\message_support en child parent /\
forall sn post,lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,post) ->rollback_ready post child.


Lemma timed_support input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz15.entry_call start(cut+1) ->
saved_pair_words Qz15.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->timed_exit_support start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached Qz15.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz15.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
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
End Qz309e.

Module Qz309f.
Import Qz1a98 Qz309e.
Import Qz307d.
Import Qz3081.
Import Qz3019 Qz1029 Qz477 Qz1ebd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz208a Qz1f71 Qz12c Qz47d Qz13e7 Qz33d Qzf5c Qz202 Qz274 Qz206 Qz207 Qz136 Qz1b20 Qz36a Qzd9f Qz3c6 Qz13d6 Qz483 Qz351 Qzf58 Qz70 Qz2c4 Qz2df Qz1c5b Qz7ca Qzf0e Qz1d0 Qza0 Qz2ec3 Qz2ec5 Qz308a Qz3067 Qz3069 Qz2ec2 Qz1e3 Qzf Qz15 Qz122d Qzaf.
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
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en ->
reached frame_iteration(dec_clock x)Qz33d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->clock y<=clock z ->
active_child en child ->reached Qz15.entry_call start Qz33d.finish_body en /\message_support en child parent /\
forall sn post,lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,post) ->rollback_ready post child.

Definition cleanup_packet_rule (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first:=
forall x y j,Qzf58.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(publication_getters start (clock y) ->publication_clears start ->receipt_saved_output x ->receipt_exit_support start x y ->cleanup_packet_sites start x y bs tx msg fence first) ->
gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.

Lemma cleanup_packet_at input ctxt s0 k cut head bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz15.entry_call start(cut+1) ->
saved_pair_words Qz15.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz15.entry_call start driver head ->
(forall x,Qzf58.driver_prefix head x ->cut+1<=clock x ->guest_arenas x) ->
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
End Qz309f.

Module Qz30a0.
Import Qz306c.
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
Import Qz1a70 Qz294c Qz1c18 Qz1c10 Qz136 Qz1b20 Qz36a Qz1212 Qz2ec5 Qz306b Qz3069 Qz1b21 Qzf Qz819 Qz1aef Qz1a0.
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
End Qz30a0.

Module Qz30a1.
Import Qz2ec7 Qz174c.
Import Qz2ea4 Qz22cc Qz96.
Import Qz307d.
Import Qz3081.
Import Qz45e.
Import Qz309d.
Import Qz3084 Qz265b.
Import Qz308c Qz1ae5 Qza01 Qzd80.
Import Qz3072 Qz2ec2.
Import Qz1b7f Qz981 Qz306a Qz980 Qz2947 Qz2948 Qz9b Qz1c6b Qz352 Qz1a82.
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
Import Qz1c6d Qz276c Qz1a94 Qz28ac Qz1f71 Qzd77 Qz12c Qz47c Qz2064 Qz47d Qz190f Qz13e7 Qz13eb Qz33d Qzf5c Qz174a Qz202 Qz2dc Qz274 Qz206 Qz207 Qz136 Qz1b20 Qz36a Qzd9f Qz483 Qz281 Qz351 Qz70 Qz1e Qz13b8 Qz2df Qz2ef Qz1c5b Qzf0e Qz1d0 Qza0 Qz2ec5 Qz3096 Qz306b Qz3098 Qz308a Qz3095 Qz309f Qz30a0 Qz306c Qz1b21 Qzf Qz352 Qz1b1f Qz18b3.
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
assert(Actual:exists result z,evaluate(Qz33d.finish_body,en)=(Some result,z) /\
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
End Qz30a1.

Module Qz30a2.
Import Qz298d.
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
Import Qz1b29 Qz21dd Qz29be Qz29bf Qz21d1 Qz284b Qz1a70 Qz2867 Qz1f71 Qz12c Qz13e7 Qz13e2 Qz200 Qz206 Qz203 Qz1b20 Qz36a Qzd9f Qz1cb6 Qz1f41 Qz2f9c Qz1e Qz13b8 Qz47f Qz1b17 Qz1c5b Qz2ec3 Qz1cb4 Qz1b21 Qzf Qz819 Qz352 Qz363 Qzaf.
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
End Qz30a2.

Module Qz30a3.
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
Import Qz2753 Qz2868 Qz12c Qzd Qzb Qz2e8 Qz13eb Qz1b30 Qz200 Qz96 Qz2d0 Qz136 Qz1b20 Qz36a Qzd9f Qz490 Qz1e Qzfa Qz1b17 Qz1b27 Qzeb Qz1b2a Qz1d0 Qza0 Qz30a2 Qz2ec5 Qz484 Qz1b21 Qz1930 Qzf Qz1ced Qz6f Qzee5 Qz1a0 Qz9b Qzb4.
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
End Qz30a3.

Module Qz30a4.
Import Qz2fcf Qz2fcb Qz980 Qz2f0f Qz2fce Qz2878 Qz157f.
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

Import Qzf1f Qzd Qz2f3f Qz13e3 Qz200 Qz136 Qz2da Qz490 Qzfc5 Qz26 Qz2f40 Qz208d Qz2efa Qz1f40 Qz1e Qz986 Qz2ef Qz7ca Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz30a3 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz11ad Qz2092 Qz1ae9 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition quiet_packet_fields {F} op (a:state 64 F) ev rec tail:=
forall h y result,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(result,y) ->
( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->
launch_handler_fields a y ev rec tail.

Lemma quiet_packet_handler tail input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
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
reached Qz15.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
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
reached Qz15.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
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
End Qz30a4.

Module Qz30a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz21e0 Qz2874 Qz2263 Qzd Qz362 Qz1b30 Qz200 Qz136 Qz490 Qz1c07 Qz487 Qz95b Qz13b8 Qzfa Qz7ca Qz1d0 Qza0 Qz30a4 Qz279 Qz980 Qz1b21 Qz1e3 Qzf Qz819 Qz15 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.

Definition quiet_cells {F}(s pre:state 64 F) ev:=
forall rec a,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
handler_outside ev rec a ->cellP s ev rec a(memory s a) ->cellP pre ev rec a(memory s a).

(* The placement conclusion of frozen_quiet is independent of every table
   parameter. Instantiate the optional table observers with an empty domain.
   All three observers require disjoint bs and tx records. Real heap data
   is handled separately, using the real relocated segments below. *)
Lemma quiet_cells_only (s pre:S) ev:
quiet_cells s pre ev ->
quiet_prefix_ok s pre ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0.
Proof.
intros Keep.
assert(Diff:~(w2n ev+80<=w2n ev))by lia.
split.
- intros rec a Fr Gap Cl Hand Cell;split;[|exact(Keep rec a Fr Gap Cl Hand Cell)].
intros owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);contradiction.
- split.
+ intros L (_ & (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & Bad & _) & _) & _);contradiction.
+ intros ws item kb (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Bad & _) & _);contradiction.
Qed.

Definition quiet_watches {F} op (a:state 64 F) ev (rec:word 64) tail:=
let body:=function_body(opcode_decl op) in
(forall h,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->
forall pre rr,evaluate(started_prefix body,h)=(rr,pre) ->launch_flow rr ->
quiet_cells a pre ev) /\
(forall h y r,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->
evaluate(body,h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,relocated_segment a p b len ->
forall x,contained_word b len x ->memory y x=memory a x).

Lemma quiet_packet_from_cells input ctxt s0 k lower (a u:S) op ev rec root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->
guest_arenas a ->
(forall e pre,reached frame_dispatch_call a(function_body(opcode_decl op))e ->state_frame e=state_frame a ->
evaluate(started_prefix(function_body(opcode_decl op)),e)=(None,pre) ->parent_push_fits pre ev) ->
quiet_watches op a ev rec tail ->
quiet_packet_fields op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X (hp & fp & sp & (Hp & _) & _ & Hi & _) Room (Prefix & Heap) h y r At Eq Eval Flow.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Eval)as Le.
destruct(frozen_quiet input ctxt s0 k lower a h y (opcode_decl op) r ev rec root stack tail l hp
ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P
(reached_trans _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le) Kind Nest X Hp Hi
(fun pre rr E L=>quiet_cells_only a pre ev(Prefix h At Eq pre rr E L))
(fun pre E=>Room h pre At Eq E) Eval Flow)
as((Place & _) & Frozen & _).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End Qz30a5.

Module Qz30a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2872 Qz29c2 Qz225f Qz2873 Qz1b30 Qz13b8 Qzfa Qz30a3 Qz30a5 Qz1ba7 Qzf Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma prefix_packet_fields (s t:S) ev rec root stack tail l bs tx msg fence first:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->guest_arenas s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
quiet_cells s t ev ->packet_reservations s t bs tx msg fence first (fun _ _=>True) ->
launch_handler_fields s t ev rec tail.
Proof.
intros Nest X (hp & fp & sp & (Hp & _) & _ & Hi & _) (owns & R & Chain) Cells Pass.
pose proof(quiet_cells_only s t ev Cells)as Pre.
destruct(frozen_rejection s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre (rejection_tail_same t ev))as(Keep & _).
pose proof(rejected_placement s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre (rejection_tail_same t ev))as(Place & _).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own & Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
End Qz30a6.

Module Qz30a7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2360 Qz29c2 Qz1a70 Qz170b Qz45e Qz1ce7 Qz1210 Qzd81 Qzf Qz819.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma fresh_output_packet sel (x z:S) hp stop bs pl rows n bo arr tx log builder msg fence first:
w2n sponge_frontier<=w2n bs ->
fresh_output x z hp stop ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations x z bs tx msg fence first sel.
Proof.
intros Floor Out RM.
destruct RM as(h & old & fresh & warm & L).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Floor
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
pose proof Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs") ltac:(discriminate))as BG.
pose proof(G(strlit "ts") ltac:(discriminate))as TG.
pose proof(layout_reservations x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0 & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(heap_fold x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_ & _ & Top).
apply(fresh_low _ _ _ _ Out);unfold contained_word in Cell;lia.
Qed.
End Qz30a7.

Module Qz30a8.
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
Import Qz21dd Qz2393 Qz21e0 Qz2360 Qz237f Qz29c2 Qz237e Qz237a Qz233d Qz2f37 Qz170b Qz45e Qz136 Qzfc5 Qz11a8 Qz428 Qz1211 Qz1ce7 Qz1210 Qz1e Qz2ef Qz30a7 Qzf Qz1a0 Qzaf Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fresh_lookup_packet sel (x z:S) hp stop bs pl rows n bo arr tx log builder msg fence first:
w2n sponge_frontier<=w2n bs ->
fresh_output x z hp stop ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations x z bs tx msg fence first sel.
Proof.
intros Floor Out (RM & Cache & Idx).
split;[|exact(fresh_output_packet sel x z hp stop _ _ _ _ _ _ _ _ _ _ _ _ Floor Out RM)].
destruct RM as(h & old & fresh & warm & L).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Floor
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs") ltac:(discriminate))as BG.
pose proof(G(strlit "ts") ltac:(discriminate))as TG.
split.
- exists stop,old,fresh,warm;exact(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
- exact(layout_message_indexes x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P (proj1 Span) Cache Idx D B Keep).
Qed.

Section Packet.
Context (e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition create_watch builder (x:S):=
(((copy_watch e x ev ev ev ev ev ev rec watch /\
(lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e x bs tx msg fence first sel)) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words e x rec).

Lemma create_pair_watch builder second early:
w2n rec<=w2n watch ->mapped e ->keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->w2n sponge_frontier<=w2n bs ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_cut early second)e(create_watch builder).
Proof.
intros Level M Layout Floor Fe Gap.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct I as(((_ & _) & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(heap_next hp size)).
{ destruct I as((((_ & Cell) & Ix & Pack) & Buf & Ga) & Words).
destruct(fresh_stack x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz & Bz & Az & Wz).
destruct(fresh_lookup_packet sel x z hp _ _ _ _ _ _ _ _ _ _ _ _ _ Floor Out Ix)as(Iz & Step).
assert(Empty:Qz21dd.preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz(packet_reservations_trans e x z _ _ _ _ _ sel Pack Step)))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch e en second _ M Layout (cut_discard_origin early second e en f args Visit))as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(entry:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at entry(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells entry z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(create_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
- exact(create2_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
Qed.
End Packet.
End Qz30a8.

Module Qz30a9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz2255 Qz192f Qz12c Qzd Qz157f Qz362 Qzfaa Qz96 Qz136 Qz2da Qzfc5 Qz1bd3 Qz483 Qz1c07 Qz487 Qz1e Qz986 Qz1c25 Qz2ef Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz30a5 Qz279 Qzf Qz15 Qz11ad Qz1e2 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition scratch_watch (o:S) ev rec q (x:S):=
cellP x ev rec q(memory o q) /\placed_frame_buffer x ev /\guest_arenas x.

Lemma expand_scratch_watch (start x z o:S) site ev rec args p ls rt r q:
panSem.code start=guest_table ->reached Qz15.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->scratch_watch o ev rec q x ->
Qz1d0.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
scratch_watch o ev rec q z.
Proof.
intros Cs Root Here Mx Fe Gap (_ & _ & Rx & N32 & N40)((Sx & Bank & Cell) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz15.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & Heap).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Hz q Rx N32 N40)Cell)]].
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.

Lemma setup_cells (start o e pre:S) f ev r:
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
mapped start ->reached Qz15.entry_call start(function_body f)e ->state_frame e=state_frame o ->
placed_frame_buffer o ev ->guest_arenas o ->
(forall rec q,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
handler_outside ev rec q ->cellP o ev rec q(memory o q) ->
forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
preserves_invocation(started_prefix(function_body f))e(scratch_watch o ev rec q)site name args) ->
evaluate(started_prefix(function_body f),e)=(r,pre) ->launch_flow r ->quiet_cells o pre ev.
Proof.
intros Kind M Site Eq Buf Arena Writers Run Flow rec q Fr Gap Clear Hand C.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(MG:memory_globals e=memory_globals o)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ae:guest_arenas e).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals e=globals o);exact Arena. }
assert(Empty:forall y:S,Qz21dd.preserves_regions o y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(proj2(proj1(proj1(setup_prefix_watch o ev ev ev ev ev ev rec q Fr Gap Clear Hand
(fun _=>True)(fun _ _ _ _=>Logic.I)e pre f r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At (((_ & Cell) & _) & B & A) Enter Eval Good.
assert(Keep:scratch_watch o ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Site At Here)as(site' & Root & H).
exact(expand_scratch_watch start x z o site' ev rec args p ls rt out q (proj1 M)Root H
(path_mapped _ _ _ _ Me At)Fr Gap Clear(conj Cell(conj B A))Enter Eval Good).
- exact(Writers rec q Fr Gap Clear Hand C site name args W Ne Here x p ls rt out z At
(conj Cell(conj B A))Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data o e ev rec q _ MG C))Logic.I)
(conj(buffer_data_transfer o e ev MG Buf)Ae)).
Qed.
End Qz30a9.

Module Qz30aa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz29c9 Qz29c2 Qz233d Qz192f Qz12c Qz2f30 Qzfaa Qz96 Qz136 Qz1bd3 Qz483 Qz1f40 Qz1e Qz1c25 Qz2f29 Qz30f Qz1d0 Qz30a8 Qz30a9 Qzf Qz15 Qz1e2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma expansion_record (start x z:S) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached Qz15.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL x ev rec x ->
Qz1d0.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
record_words x z rec.
Proof.
intros Cs Root Here Mx Fr Gap ((Sx & _) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz15.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & Heap).
intros i Le;unfold gas_cell;apply Hz;
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;
try (intro Alias;apply(f_equal (@w2n 64))in Alias);
first [rewrite !frame_slot_offset in Alias by(change(dimword 64)with 18446744073709551616;lia)|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)];lia.
Qed.

Lemma expand_create_watch sel (start e x z:S) site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first builder:
panSem.code start=guest_table ->reached Qz15.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder x ->
Qz1d0.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder z.
Proof.
intros Cs Root Here Mx Fr Gap Clear ((((_ & Cell) & Ix & Pack) & Buf & Ga) & Words) Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(expand_scratch_watch start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear
(conj Cell(conj Buf Ga)) Enter Body Fl)as(Cz & Bz & Az).
pose proof(expansion_record start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(expand_cells start x z x site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as((D & B & Keys & Writes) & _).
assert(Empty:preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj _ _))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
- pose proof(proj1(proj1(proj1 Cell)))as Ex.
pose proof(proj1(proj1(proj1 Cz)))as Ez.
exact(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj Ex Ix)Keys (eq_trans Ez(eq_sym Ex)) D B(fun a A=>Writes a(or_introl A)))).
- exact(packet_reservations_trans e x z _ _ _ _ _ sel Pack (launch_expand_packet sel start x z ev rec site args p ls rt r bs tx msg fence first
Cs Root Here Mx Fr Gap (proj1 Cell) Buf Ga Enter Body Fl)).
Qed.
End Qz30aa.

Module Qz30ab.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz233f Qz29c2 Qz2448 Qz12c Qzd Qz2f31 Qz2f34 Qz2f36 Qz2f3a Qze93 Qz45e Qz200 Qz96 Qz136 Qz11a8 Qz1cc6 Qz1f40 Qz1f46 Qz1e Qze13 Qz2ef Qz2f00 Qz7ca Qz30f Qz1d0 Qz489 Qz30a8 Qz3033 Qz1e3 Qzf Qz1d85 Qz15 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_getter_watch sel q input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order (Ie & (Idx & Target) & _) Level Here x p ls rt r z At ((((_ & Cell) & Index & Pack) & Buf & Ga) & Words) Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(readable_inv_anch input ctxt s0 k lower a u e x ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(creation_runtime start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(cut_invocation_anchor a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(creator_getter_cells input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass & Post & Cells & Linked).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(readable_account_high input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into (proj1 Ic) key Phase Addr Sp ltac:(lia) ltac:(lia) U P Body Time). }
assert(Empty:preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct Iz as((Sz & _) & Bz & Az).
refine(conj(conj(conj(conj Empty (conj Sz(conj _ (eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell) base cap E F).
- refine(packet_reservations_trans e x z _ _ _ _ _ sel Pack _).
refine(packet_reservations_trans x c z _ _ _ _ _ sel (packet_reservations_frame x c _ _ _ _ _ sel eq_refl) _).
exact(receipt_getter_packet sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key (readable_key_reads bs tx msg fence first c key Key (proj2(proj2 Ic))) Addr Ic).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qz30ab.

Module Qz30ac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz233f Qz2278 Qz29c6 Qz2331 Qz29c2 Qz237a Qz233d Qz21e1 Qz21e2 Qz2f3a Qz157f Qz362 Qz45e Qz200 Qz136 Qz11a8 Qz1c07 Qz428 Qz1cc6 Qz487 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qz30aa Qz30ab Qz30a8 Qz30a5 Qz1e3 Qzf Qz15 Qz2f5e Qzb4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_setup_watch sel input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
forall q,copy_clear ev rec q ->handler_outside ev rec q ->cellP e ev rec q(memory e q) ->
create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e x bs tx msg fence first sel).
assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 (Ix & Lx);split.
- exact(indexes_operand x z _ _ _ _ _ _ _ _ _ _ _ _ (proj1 D0) Ix).
- exact(packet_reservations_trans e x z _ _ _ _ _ sel Lx
(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0)))). }
refine(checked_pair_watch e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(create_pair_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)
e r pre (reached_root _ _) _ Run Flow).
- intros site f args [->|(-> & ->)] Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(expand_create_watch sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder
C V Hw (path_mapped _ _ _ _ M At) Fr Gap Clear I Enter Body Fl).
+ exact(creation_getter_watch sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:preserves_regions e e ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Ix(packet_reservations_frame e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma creation_setup_packet sel input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
quiet_cells e pre ev /\record_words e pre rec /\
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(creation_setup_watch sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(creation_site e ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qzb4.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Watch _ Cls Hand Cell)as(((_ & Result) & _) & Words).
exact(conj Words Result).
Qed.
End Qz30ac.

Module Qz30ad.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz233f Qz29c2 Qz2448 Qz233d Qz2f3a Qz45f Qz1b30 Qz45e Qz200 Qzfc5 Qz26 Qz11a8 Qz1caf Qz428 Qz487 Qz2ef2 Qz2efa Qz1f40 Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz30a6 Qz1c07 Qz30a5 Qz30ac Qz30a3 Qz1ba7 Qz1e3 Qzf Qz15 Qz2f5e Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_packet_prefix_at root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_handler_fields a pre ev rec tail /\quiet_cells a pre ev /\record_words e pre rec /\
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations a pre bs tx msg fence first (fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb (Floor & Order & Ix & _) Target Chain pre r Run Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(creation_setup_packet (fun _ _=>True) input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells & Words & Index & Pack).
assert(Q:quiet_cells a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal (@memory 64 _) Ea).
rewrite <-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _ (f_equal (@memory_globals HostMemory.HostMemory) Ea) Cell). }
pose proof(packet_reservations_trans a e pre _ _ _ _ _ _ (packet_reservations_frame a e _ _ _ _ _ _ Ea) Pack)as Pass.
exact(conj(prefix_packet_fields a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass)
(conj Q(conj Words(conj Index Pass)))).
Qed.
End Qz30ad.

Module Qz30ae.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz30a5 Qz233f Qz2378 Qz29c2 Qz2448 Qz233d Qzd Qz1cc8 Qz13e3 Qz1b30 Qz200 Qz490 Qzfc5 Qz26 Qz11a8 Qz483 Qz1cc6 Qz2efa Qz1d1 Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz30ad Qz2ff0 Qz2fee Qz30a3 Qz1ba7 Qz1e3 Qzf Qz15 Qz2f5e Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Definition create_after_setup (a e t:S) d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:Prop:=
forall pre caller ls rt mid,
evaluate(creation_prefix d,e)=(None,pre) ->memory_globals pre=memory_globals caller ->
caller_path create_mark (creation_binding d) caller (creation_handler d) e ->
Qz1d0.entry_call caller(strlit "generic_create")(creation_args d)gc_body ls rt ->
reached(creation_handler d)e gc_body(set_locals ls(dec_clock caller)) ->
creation_outcome caller(set_locals ls(dec_clock caller))mid t r ->
launch_handler_fields a pre ev rec tail ->quiet_cells a pre ev ->record_words e pre rec ->
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations a pre bs tx msg fence first (fun _ _=>True) ->
launch_handler_fields a t ev rec tail.

Lemma creation_packet_exit root stack tail l input ctxt s0 k lower(a u e t:S) ev rec bs pl rows n bo arr tx log msg fence first builder d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
create_after_setup a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r ->
launch_handler_fields a t ev rec tail /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->executing_stack_state t ev rec).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow After.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
split.
2:{ intros ex Eq;subst r.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(creation_op_parent input ctxt s0 k lower a u e t d ev rec _ D U P Site Handler Body Low
Me Fr Gap Ctx Run eq_refl)as[(((St & _) & _) & _)|((v & Bad) & _)];[exact St|discriminate Bad]. }
pose proof(creation_packet_prefix_at root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- exact(proj1(Prefix t _ Early eq_refl)).
- destruct(Prefix pre None Pre Logic.I)as(Fields & Cells & Words & Index & Pack).
exact(After pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Index Pack).
Qed.

Lemma creation_packet_handler root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
(op=240 \/op=245) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec) ->
(forall d e t r,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
create_after_setup a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready After.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl op)=creation_handler d)by(rewrite Kind;destruct d;reflexivity).
unfold launch_handler_sites;rewrite Decl.
assert(Exit:forall e t r,reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
launch_handler_fields a t ev rec tail /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->executing_stack_state t ev rec)).
{ intros e t r At Eq Run Flow.
pose proof(Ready d e Kind At Eq)as ContextE.
exact(creation_packet_exit root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first builder d r
D U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain ContextE Run Flow
(After d e t r Kind At Eq ContextE Run Flow)). }
split.
- intros h y v At Eq Run;exact(proj1(Exit h y _ At Eq Run Logic.I)).
- intros h y ex At Eq Run.
destruct(Exit h y _ At Eq Run eq_refl)as(Fields & Stack).
destruct(Stack ex eq_refl)as((V & C & E & _) & _).
exact(conj V(conj C(conj E Fields))).
Qed.
End Qz30ae.

Module Qz30af.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz2e9 Qz21df Qz21e0 Qz2346 Qz29c2 Qz2462 Qz2448 Qz233d Qz12c Qzd Qz1cc8 Qz2f07 Qz2f34 Qz2f62 Qz2f66 Qze93 Qz362 Qz45e Qz200 Qz96 Qz2d0 Qz136 Qz24e Qzd9f Qz1c4c Qz11a8 Qz1c07 Qz1f41 Qz1f46 Qz1e Qze13 Qz2ef Qz2f2a Qz2f2e Qz2f00 Qz7ca Qz30f Qz1d0 Qz3033 Qz1248 Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Definition creation_cells (a x:S) ev:=
forall rec q,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
handler_outside ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
cellP a ev rec q(memory a q) ->cellP x ev rec q(memory a q).

Definition creation_live (a e o:S) ev rec bs pl rows n bo arr tx log builder msg fence first (x:S):=
qbb o ev rec x /\creation_cells a x ev /\record_words e x rec /\
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations a x bs tx msg fence first (fun _ _=>True).

Lemma creation_above (a e o x z:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->qbb o ev rec z ->
(forall q,w2n rec<=w2n q ->memory z q=memory x q) ->
creation_cells a x ev ->record_words e x rec ->
creation_cells a z ev /\record_words e z rec.
Proof.
intros Fr Gap Ix Iz High Quiet Words.
split.
- intros rec' q Fr0 G Cl Hand Away C.
pose proof(Quiet rec' q Fr0 G Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
refine(conj(proj1(proj1 Iz))(conj _ (eq_trans(High q (proj1(proj2(proj2 Cl))))(proj2(proj2 Cell))))).
assert(Same:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell) base cap E F).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma creation_sender_live input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(Ix0 & Quiet & Words & Index & Pack) Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(direct_get_account input ctxt s0 k lower a u h o ev rec gc_m1 gc_body site args
Decl U P Site R DRun Low M Fr Gap Here (sender_runtime h M _) x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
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
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Index))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res. }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(readable_key_regions bs tx msg fence first h c addr
(regions_frame h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(creator_getter_cells input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_ & Post & _).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(readable_account_high input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into (proj1 Ic) addr (readable_frame true x c tx addr eq_refl Phase) Addr Sp ltac:(lia) ltac:(lia) U P Body Lz). }
destruct(creation_above a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
refine(packet_reservations_trans x c z _ _ _ _ _ _ (packet_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
exact(receipt_getter_packet (fun _ _=>True) input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr (readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic))) Addr Ic).
Qed.
End Qz30af.

Module Qz30b0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2f5f Qz2ef2 Qz1b29 Qz21e0 Qz233f Qz2378 Qz29c6 Qz2331 Qz29c2 Qz233d Qz21e1 Qz12c Qzb Qz1cc8 Qz1cc9 Qz1b30 Qz1c53 Qz11a8 Qz483 Qz1c07 Qz1cc1 Qz1cc6 Qz487 Qz1d1 Qz1e Qz13b8 Qz2ef Qz1d0 Qza0 Qza1 Qz30ae Qz30a3 Qz30a2 Qz30a6 Qz30a5 Qz1ba7 Qzf Qz2f5e Qzaf Qzb4.
Import Qz30af Qz286a Qz2259 Qz2257 Qz2873 Qz1c4c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_fields_frame (a mid t:S) ev rec tail:
state_frame t=state_frame mid ->launch_handler_fields a mid ev rec tail ->launch_handler_fields a t ev rec tail.
Proof.
intros E;unfold launch_handler_fields,launch_packet_sites,bank_placement,gas_cell.
now rewrite(f_equal memory E:memory t=memory mid).
Qed.

Lemma creation_packet_fields (s t:S) ev rec root stack tail l bs tx msg fence first:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->guest_arenas s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
creation_cells s t ev ->packet_reservations s t bs tx msg fence first (fun _ _=>True) ->
launch_handler_fields s t ev rec tail.
Proof.
intros Nest X (hp & fp & sp & (Hp & _) & _ & Hi & _) (owns & R & Chain) Cells Pass.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Keep:frozen_launch s t ev).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x Nest X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi x Own High)as(_ & Hand & _).
exact(proj2(proj2(Cells rec x Fr Gap Cls Hand Away Cell))). }
pose proof(watched_placement s t ev rec tail l Fr Gap X (fun x=>Cells rec x Fr Gap) Keep)as(Place & _).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own & Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.

Lemma creation_local_tail root stack tail l (a mid post w:S) ev rec bs tx msg fence first r:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
creation_cells a mid ev ->packet_reservations a mid bs tx msg fence first (fun _ _=>True) ->
state_frame post=state_frame mid ->mapped post ->
evaluate(Qz1c53.after_started,post)=(r,w) ->launch_flow r ->
launch_handler_fields a w ev rec tail.
Proof.
intros Nest X Arena Chain Quiet Pass E M Run Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Q:creation_cells a post ev).
{ intros z q F G Cl H Away C.
exact(cellP_data mid post _ _ _ _ (f_equal (@memory_globals HostMemory.HostMemory) E)(Quiet z q F G Cl H Away C)). }
apply(creation_packet_fields a w ev rec root stack tail l bs tx msg fence first Nest X Arena Chain).
- intros z q F G Cl H Away C.
exact(phrase_cell _ post w ev z 1 _ q _ started_tail_checked M F G (proj1 Cl)(Q z q F G Cl H Away C)Run Flow).
- destruct(creation_site a ev rec 112 Fr Gap(proj1 X)eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qzb4.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I E0;apply Qzb4.offset_equal in E0;change(dimword 64)with 18446744073709551616 in *;cbn[refund_frame_fields List.In]in I;intuition lia. }
pose proof(proj1(proj1(Q rec _ Fr Gap Cls Hand Away Cell)))as St.
refine(packet_reservations_trans a mid w _ _ _ _ _ _ Pass _).
refine(packet_reservations_trans mid post w _ _ _ _ _ _ (packet_reservations_frame mid post _ _ _ _ _ _ E) _).
exact(refund_reservations post w _ _ _ _ _ _ (refund_stack _ post w ev rec 1 _ started_tail_checked M Fr St Run Flow)).
Qed.

Definition creation_result_fields (a mid:S) ev rec tail bs tx msg fence first (rr:option(result 64)):Prop:=
(creation_cells a mid ev /\packet_reservations a mid bs tx msg fence first (fun _ _=>True)) \/
((rr=Some(panSem.Return(ValWord(n2w 1))) \/ (exists ex,rr=Some(Exception(strlit "EvmErr")ex))) /\
launch_handler_fields a mid ev rec tail).

Definition create_body_fields (a e:S) d ev rec tail bs pl rows n bo arr tx log msg fence first builder:Prop:=
forall en mid rr,
reached(creation_handler d)e gc_body en ->
evaluate(gc_body,en)=(rr,mid) ->finish_or_error rr ->
quiet_cells a en ev ->record_words e en rec ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations a en bs tx msg fence first (fun _ _=>True) ->
creation_result_fields a mid ev rec tail bs tx msg fence first rr.

Lemma creation_after_body root stack l (a e t:S) d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->mapped e ->finish_or_error r ->
create_body_fields a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder ->
create_after_setup a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r.
Proof.
intros Nest X Arena Chain Me Flow Body pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Ix Pass.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:quiet_cells a en ev).
{ intros c q Fr Gap Cl Hand Cell.
exact(cellP_data pre en _ _ _ _ (f_equal (@memory_globals HostMemory.HostMemory) Eq)(Cells c q Fr Gap Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(packet_reservations_trans a pre en _ _ _ _ _ _ Pass (packet_reservations_frame pre en _ _ _ _ _ _ Eq))as Pn.
clear Eq.
pose proof(fun rr Call F=>Body en mid rr At Call F C W Index Pn)as Step.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- apply(creation_fields_frame a mid t ev rec tail Back).
destruct(Step _ Throw eq_refl)as[(Q & P)|(_ & Result)];[|exact Result].
exact(creation_packet_fields a mid ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q P).
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1cc9.frame_set_var mid _ val _).
apply(creation_fields_frame a w t ev rec tail Back).
destruct(Step _ Call Logic.I)as[(Q & P)|([Eq|(ex & Eq)] & Result)].
+ assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
exact(creation_local_tail root stack tail l a mid post w ev rec bs tx msg fence first r Nest X Arena Chain Q P F Mp Tail Go).
+ injection Eq as E;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
refine(creation_fields_frame a mid w ev rec tail _ Result). rewrite(Qz1c53.started_skip post w ret Hs Tail). exact F.
+ discriminate Eq.
Qed.
End Qz30b0.

Module Qz30b1.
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
Import Qz22cc Qz2448 Qz12c Qzb Qz45e Qz11a8 Qz2fa6 Qzf Qz1197 Qz1a0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_tables_at_live (w:S) bs pl rows n bo arr tx log builder msg fence first:
launch_for w msg ->lookup_indexes w bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables w bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\
exists m ca sender sp fp,has_word w(strlit "cm")m /\
gas_cell w m 32=panSem.Word ca /\created_key w bs tx msg fence first ca /\
gas_cell w m 16=panSem.Word sender /\readable_key bs tx msg fence first w sender /\
has_word w(strlit "child_mark")sp /\has_word w(strlit "child_mem_mark")fp /\
w2n m+176<=w2n sp /\FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros(b & pl0 & rows0 & n0 & bo0 & arr0 & t & log0 & builder0 & f & i & m & ca & sender & sp & fp &
(R0 & _ & Fields & Links) & _ & Floor & Cm & Addr & K & Snd & Key & Rest) (R & _ & Reads).
pose proof R as(hp & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fence & Msg & Bound & B & T & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B0 & T0 & _).
rewrite B in B0;injection B0 as <-;rewrite T in T0;injection T0 as <-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
assert(Move:forall k,created_key w bs tx msg f i k ->created_key w bs tx msg fence first k).
{ intros k (Al & Low & X & (h & old & fresh & warm & P & A & L & G & _ & _ & _ & _ & Tail) & Own).
unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))). }
exists m,ca,sender,sp,fp.
refine(conj Cm(conj Addr(conj(Move ca K)(conj Snd(conj _ Rest))))).
destruct Key as[L|H];[now left|right;exact(Move sender H)].
Qed.
End Qz30b1.

Module Qz30b2.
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
Import ListNotations.
Import Qz2294 Qz22cc Qz24dc Qz241c Qz241f Qz243b Qz240d Qz29c2 Qz2448 Qz223d Qz1a70 Qzd6e Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz11a8 Qz1e Qz95b Qze13 Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qzf0f Qz3033 Qz1e3 Qzf Qz819 Qz1197 Qz15 Qz848 Qzd7b Qz89e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma indexed_transfer_lookup {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R & Read & Floor & Links) (_ & Gap).
refine(conj R(conj _ Read)).
destruct R as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh _ Tx Member)as(pre & item & post & ListEq & (Slot & Size & _)).
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Links _ Member)as(h & row & H & Cell & Tr).
pose proof(proj2 Slot)as Field.
rewrite Field in Cell;injection Cell as Eq.
pose proof(Floor _ _ Member Field)as Bound.
pose proof(reusable_address_unique s hp h item row (proj1(proj1 Group item It))(proj1 Tr)Eq)as Same;subst row.
exists hp,item;refine(conj Ptr(conj Slot(conj(conj (proj1(proj1 Group item It))(proj2 Tr))(conj Size _)))).
lia.
Qed.

Theorem nonce_commit_relocation input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_modify_state_commit) en ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "addr")addr ->readable_key bs tx msg fence first en addr ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
relocation_step en t bs tx msg fence first.
Proof.
intros D start Site Path (R & Ix & Fields & Links) J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:separated_account_commit_key tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(created_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem indexed_nonce_packet input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz15.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
packet_reservations s t bs tx msg fence first (fun _ _=>True).
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(proj1(dispatch_table_bounds input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd (proj1 I) J))as Order.
pose proof(indexed_transfer_lookup s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\packet_reservations s z bs tx msg fence first (fun _ _=>True)).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Created). }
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
- refine(packet_reservations_trans s g z _ _ _ _ _ _ (packet_reservations_frame s g _ _ _ _ _ _ E) _).
exact(receipt_getter_packet (fun _ _=>True) input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia) Floor ca (readable_key_reads bs tx msg fence first g ca Kg (proj1(proj2 L))) Arg
(lookup_indexes_data s g _ _ _ _ _ _ _ _ _ _ _ _ IxS (f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E))). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(nonce_commit_relocation input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as Move.
refine(packet_reservations_trans s z t _ _ _ _ _ _ Rz _).
pose proof(relocation_trans z u t _ _ _ _ _ (relocation_heap z u _ _ _ _ _ hp top Frame)
(relocation_trans u last t _ _ _ _ _ Move (relocation_frame last t _ _ _ _ _ End)))as Tail.
intros X Rx;destruct(Tail X Rx)as(Rt & Fix0);split;[exact Rt|].
intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell).
Qed.
End Qz30b2.

Module Qz30b3.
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
Import Qz22cc Qz241f Qz29e4 Qz29c2 Qz223d Qz2431 Qzd6e Qz1d8 Qz12c Qzb Qz2eff Qz2f12 Qz2f0a Qz45e Qz200 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qz30b2 Qz1e3 Qzf Qz1197 Qz15.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_prelude_packet bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
packet_reservations s z bs tx msg fence first (fun _ _=>True).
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
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
pose proof(launch_created_mark c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(indexed_nonce_packet input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia))as Nonce.
refine(packet_reservations_trans s e z _ _ _ _ _ _ _
(packet_reservations_trans e f z _ _ _ _ _ _ Nonce (packet_reservations_frame f z _ _ _ _ _ _ F))).
assert(Move:relocation_step s e bs tx msg fence first).
{ refine(relocation_trans s a e _ _ _ _ _ (relocation_frame s a _ _ _ _ _ A) _).
refine(relocation_trans a b e _ _ _ _ _ (proj2 Step) _).
refine(relocation_trans b c e _ _ _ _ _ (relocation_frame b c _ _ _ _ _ B) _).
exact(relocation_trans c v e _ _ _ _ _ Marked (relocation_frame v e _ _ _ _ _ E)). }
intros X Rx;destruct(Move X Rx)as(Re' & W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End Qz30b3.

Module Qz30b4.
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
Import Qz505 Qz22cc Qz29cc Qz29c6 Qz2b6c Qz29c2 Qz21e1 Qz1a70 Qzd Qzb Qz45e Qz26 Qz11a8 Qz1e Qz2ef Qz2f00 Qz7ca Qz1d0 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_alive_packet sel input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->packet_reservations en z bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Time Sponge Ix Addr Created Sp Low Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz1d0.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz1d0.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached Qz15.entry_call start(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof(created_key_keep en x bs tx msg fence first target (preserve_reservations_frame en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(created_key_reads x bs tx msg fence first target Cx(proj2(proj2 I)))as(Tx & Bl).
pose proof(resident_packet sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B (N.le_trans _ _ _ Time Ck) Sponge target Tx Bl eq_refl (proj1 I))as Keep.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ intros q G.
change(memory last q=memory en q).
rewrite(f_equal fst Data:memory last=memory u).
exact(readable_optional_high input ctxt s0 k x y target _ q sp lower bs pl rows n bo arr tx log builder msg fence first
D At (proj1 I)(or_intror Tx) eq_refl Sp G (N.le_trans _ _ _ Low G) U P B (N.le_trans _ _ _ Time Ck)). }
refine(packet_after_frame en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(packet_reservations_trans en y last _ _ _ _ _ sel (packet_reservations_trans en x y _ _ _ _ _ sel (packet_reservations_frame en x _ _ _ _ _ sel eq_refl) Keep) (refund_reservations y last _ _ _ _ _ sel (refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal (fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End Qz30b4.

Module Qz30b5.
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
Import Qzd80 Qz1725 Qz234b Qz22cc Qz29c2 Qz1a70 Qz265b Qz12c Qzb Qz2f1d Qz2f1c Qz17d9 Qz136 Qz11a8 Qz2ef2 Qz1e Qz1abe Qz36b Qza0 Qzf Qza12 Qz1a0 Qze32 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_packet sel {F}(s t:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
packet_reservations s t bs tx msg fence first sel /\
(forall q,w2n heap_limit<=w2n q ->memory t q=memory s q).
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & _ & Lim & _).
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
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
split.
- intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(join_reservations en bs tx msg fence first O X Rm
(preserve_reservations_frame s en _ _ _ _ _ Entry X Old))as Joined.
assert(Bs:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(Tx:Both tx 72)by(left;left;right;split;reflexivity).
assert(Msg:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(resident_warm_owned en fin bs tx msg fence first r hp ca (n2w 1) rv Both Bs Tx Msg
Me Joined (or_introl SlotE) Re H Query Tab Key V SetCall)as(Post & Keep & _).
split.
+ exact(runtime_subset t bs tx msg fence first X Both
(owning_state_frame fin t bs tx msg fence first Both Exit Post)(fun b len I=>or_intror I)).
+ intros b len q Part _ _ Cell.
rewrite(f_equal (@memory 64 _) Exit:memory t=memory fin), (Keep b len q (or_intror Part) Cell).
now rewrite(f_equal (@memory 64 _) Entry:memory en=memory s).
- intros q Hi;rewrite(f_equal (@memory 64 _) Exit:memory t=memory fin).
rewrite(arbitrary_key_set_high en fin hp r ca(n2w 1)rv Re H Lim Me Tab Key V SetCall q Hi).
now rewrite(f_equal (@memory 64 _) Entry:memory en=memory s).
Qed.
End Qz30b5.

Module Qz30b6.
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
Import Qz2e9 Qz2c1 Qz234b Qz22cc Qz29c2 Qz12c Qzd Qzb Qz1cc8 Qz2f1d Qz2f1e Qz17d9 Qz136 Qz24e Qz2ef2 Qz1f46 Qz1e Qz169d Qz30f Qz1d0 Qza0 Qz30af Qz30b5 Qz1248 Qz169b Qzf Qz1d85 Qz1029 Qze99 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_warm_run (s z:S) p ls rt rv:
mapped s ->Qz1d0.entry_call s(strlit "warm_address")Qz234b.warm_args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
exists t,evaluate(warm_call,s)=(None,t) /\state_frame t=state_frame z.
Proof.
intros M(vs & Args & Look & Tick)Run.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
assert(Value:rv=ValWord(n2w 0)).
{ set(en:=set_locals ls(dec_clock s))in *.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),en)=(Some(panSem.Return rv),z))in Run.
destruct(returning_sequence warm_mark _ en z rv eq_refl Run)as(mid & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as E _;exact(eq_sym E)|discriminate End]. }
subst rv;apply N.eqb_neq in Tick.
unfold warm_call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Tick,fix_clock_evaluate,Run.
assert(OK:bool_decide(shape_of(ValWord(n2w 0:word 64))=One)=true)by(apply bool_decide_spec;reflexivity). rewrite OK. eexists;split;reflexivity.
Qed.

Lemma creation_warm_live (a e o s:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "warm_address")args.
Proof.
intros M Fr Gap Link Tr K Created Here x p ls rt r z Route (Ix & Quiet & Words & Idx & Pack) Enter Body Fl.
assert(E:x=s /\args=Qz234b.warm_args).
{ change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
pose proof(creation_warm_invocation s o ev rec site _ M Fr Gap
(creation_runtime_row s ev bs pl rows n bo arr tx log builder msg fence first (proj1 Idx)Link)Here
s p ls rt r z Route Ix Enter Body Fl)as Iz.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(warm_address_no_evm(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(creation_warm_run s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(executing_scratch_ptr s ev rec Ex)as(sp & _ & Low & High).
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)
as(_ & _ & It & _).
destruct(creation_warm_packet (fun _ _=>True) s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)
as(Pass & Above).
assert(H:forall q,w2n rec<=w2n q ->memory z q=memory s q).
{ intros q I;rewrite <-(f_equal memory Exit:memory t=memory z);apply Above;change(w2n heap_limit)with scratchStart;lia. }
destruct(creation_above a e o s z ev rec Fr Gap Ix Iz H Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj(lookup_indexes_frame t z _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Exit)It)_)))).
refine(packet_reservations_trans a s z _ _ _ _ _ _ Pack _).
exact(packet_reservations_trans s t z _ _ _ _ _ _ Pass (packet_reservations_frame t z _ _ _ _ _ _ (eq_sym Exit))).
Qed.
End Qz30b6.

Module Qz30b7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz29c6 Qz1d8a Qz29c2 Qz21e1 Qzd77 Qz12c Qzd Qz972 Qzb Qz96 Qz136 Qz9d Qz9c Qz2da Qz1c4c Qz487 Qz1f41 Qz1f44 Qz1e Qz49e Qzee9 Qz2f29 Qza1 Qz30af Qz4a1 Qzf Qzc7 Qzb4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_live_local (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
Live x ->qbb o ev rec z ->Live z.
Proof.
intros Fr Gap G D B Keep (Ix & Quiet & Words & Idx & Pack) Iz.
assert(Low:operand_heap x z).
{ refine(conj G(conj D(conj B _))).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia]. }
refine(conj Iz(conj _ (conj _ (conj _ _)))).
- intros rec' q F Gp Cl Hand Away C.
pose proof(Quiet rec' q F Gp Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
refine(conj(proj1(proj1 Iz))(conj _ _)).
+ assert(Eq:forall j,List.In j [8;232] ->gas_cell z ev j=gas_cell x ev j).
{ intros j J;unfold gas_cell;apply Keep;intros i I Eq;apply offset_equal in Eq;
cbn[refund_frame_fields List.In]in J,I;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
intros b c H K;rewrite Eq in H,K by(cbn;auto);exact(proj1(proj2 Cell)b c H K).
+ refine(eq_trans(Keep q _) (proj2(proj2 Cell))).
intros i [<-|I];[apply(proj1 Hand);cbn;auto 8|exact(Away i I)].
- intros i L;rewrite <-(Words i L);unfold gas_cell;apply Keep.
intros j J E;apply(f_equal w2n)in E.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(j<280)by(cbn[refund_frame_fields List.In]in J;intuition lia).
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx)(fun k _=>f_equal (fun g=>FLOOKUP g k) G)
ltac:(now rewrite G) D B (proj2(proj2(proj2 Low))))).
- exact(packet_reservations_trans a x z _ _ _ _ _ _ Pack
(refund_reservations x z _ _ _ _ _ _ (refund_memory x z Low))).
Qed.

Lemma creation_live_data (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z.
Proof.
intros Fr Gap E D B L.
exact(creation_live_local x z Fr Gap (f_equal snd E:globals z=globals x) D B
(fun q _=>f_equal (fun m=>m q)(f_equal fst E:memory z=memory x)) L (qbb_data o x z ev rec E (proj1 L))).
Qed.

Lemma creation_live_store (x z:S) dst val r:
frame_record ev ->w2n rec+104<=w2n ev ->slot_write[64;72;184]dst val=true ->
Live x ->evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->Live z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1 L)as Ix.
pose proof(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
refine(creation_live_local x z Fe Gap (proj2(store_keeps_bindings _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In refund_frame_fields]in In|-*;tauto.
Qed.

Lemma creation_live_clear (x z:S) r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->Live x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->Live z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(retclear_light_r x z o ev rec r Mx Fe Gap(proj1 L)Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1 L)))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qzc7.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(creation_live_local x y Fe Gap G D B _ L Iz) end.
intros q Free;apply Keep;intros i I;apply Free;cbn[refund_frame_fields List.In]in I|-*;tauto.
Qed.
End LocalWrite.
End Qz30b7.

Module Qz30b8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd77 Qz136 Qz1c4c Qz1cc2 Qz1f42 Qz1f44 Qz1e Qz2ef Qz4a8 Qz30f Qz489 Qz30af Qz30b7 Qzf Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_gas_live root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
calls_here site f args ->preserves_invocation root h Live site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 L)as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->
forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[refund_frame_fields List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(charge_inv_q root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_live_local a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap
(charge_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ state_charge_leaves r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q (Free q H)).
- pose proof(credit_inv_light root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_live_local a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap
(credit_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ [strlit "min"] r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q (Free q H)).
Qed.
End LocalWrite.
End Qz30b8.

Module Qz30b9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz29c2 Qz2332 Qzd77 Qz136 Qz1f44 Qz1e Qz2f29 Qz30f Qz489 Qz30af Qz1a68 Qzf Qz13fe Qz1b2b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_stack_live root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
stack_effect f=true ->calls_here site f args ->preserves_invocation root h Live site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At L Enter Run Flow.
destruct L as(Ix & Quiet & W & Idx & Pack).
pose proof(proj1(proj1 Ix))as Sx.
pose proof(stack_inv_q root h o ev rec site f args M Fr Gap Check Here x p ls rt r z At Ix Enter Run Flow)as Iz.
destruct(stack_call_catalog_observation root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj Iz(conj _ (conj _ (conj _ _)))).
- intros rec' q F G Cl Hand Away C.
pose proof(Quiet rec' q F G Cl Hand Away C)as Cell.
exact(packet_stack_writer root h ev rec' q _ M Fr G (proj1 Cl)site f args Check Here x p ls rt r z At Cell Enter Run Flow).
- intros i I.
exact(proj2(saved_writer_cell root h ev rec (rec+n2w i)%w _ M Fr Gap (or_introl(ex_intro _ i(conj I eq_refl)))
site f args Check Here x p ls rt r z At (conj Sx(W i I)) Enter Run Flow)).
- refine(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1 Sx))Idx) _ _ D B Low)).
+ intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ apply Keys;now left.
- refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
apply packet_reservations_low.
+ intros X R;refine(runtime_tables_heap_frame x z _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
+ intros q _ H;exact(Low q H).
Qed.
End LocalWrite.
End Qz30b9.

Module Qz30ba.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz505 Qz2448 Qzd77 Qz1bd7 Qze14 Qz1cc8 Qz2e89 Qz45e Qz200 Qz136 Qz24e Qz1cc0 Qz487 Qz1974 Qz1c2f Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qz2fea Qz30af Qz30b8 Qz30b7 Qz30b9 Qz2fe9 Qz1248 Qzf Qz1029 Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_checked_live (s t:S) stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Live s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s Live site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Live t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fe Gap)as T.
refine(mapped_lexical_check stmt s Live (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p)
(writes_or_reads(create_direct writers)) M (fun x z _=>T x z) _ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(creation_live_clear a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(creation_live_store a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Live f Ar T M site args Here). }
unfold create_direct in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply lexical_invocation_from_reached.
exact(creation_stack_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Live _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply lexical_invocation_from_reached.
exact(creation_gas_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap (or_introl Cg) Here).
+ apply bool_decide_spec in Credit;apply lexical_invocation_from_reached.
exact(creation_gas_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap (or_intror Credit) Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.

Lemma creation_live_prefix input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(creation_checked_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct L as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(creation_sender_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End Qz30ba.

Module Qz30bb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2448 Qz2e3 Qz143a Qzd77 Qzdaa Qz1bd7 Qz1cc8 Qz2e89 Qz45e Qz200 Qz136 Qz24e Qz483 Qz1c2d Qz487 Qz1d1 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qza1 Qz2fea Qz30af Qz30ba Qz30b7 Qz2fe9 Qz1248 Qzf Qz15 Qz1c54.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_live_stage (en:S) p mark c yes b (s t:S) r arm:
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
refine(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre u Fr Gap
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
- exact(creation_checked_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap Iu (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_live_first_cut input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest1 m /\P m /\evaluate(gc_rest1,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(creation_live_stage a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ h t r
(fun _=>false) M Fr Gap C1 _ (proj1(proj2 creation_pointer_checks)) _ (reached_root _ _) Run Flow).
- intros y v;exact(creation_live_prefix input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first y v
D U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_live_to_nonce input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site f args,create_reads f=true ->calls_here site f args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site f args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_live_first_cut input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct creation_pointer_checks as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 gc_rest1,m)=(v,y) ->launch_flow v ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first y).
{ intros y v;exact(creation_checked_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first m y _ v create_reads
K (path_mapped _ _ _ _ M Visit) Fr Gap Im (Reads m Visit Im)). }
destruct(creation_live_stage a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ m last r
create_inc M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here)) Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End Qz30bb.

Module Qz30bc.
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
Import Qz2e9 Qz234b Qz22cc Qz29c2 Qz1a70 Qzd Qzb Qz2f16 Qz1cc8 Qz2e89 Qz2f1b Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qze93 Qz17d9 Qz200 Qz136 Qz24e Qz483 Qz2ef2 Qz1f46 Qz1e Qz2ef Qz7ca Qz169d Qz30f Qz1d0 Qza0 Qz30b4 Qz30af Qz30b6 Qz30bb Qz1248 Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_alive_live input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Quiet & Words & Ix & Pack) Enter Body Fl.
assert(Read:creation_read_entry s ev).
{ destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(direct_alive_readable input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_alive_seed s ev M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz234b.warm_args after_alive_cut)w site x)in L.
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
cbn[Qz234b.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr w ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
destruct(creation_alive_packet (fun _ _=>True) input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass & High).
pose proof(proj1(created_alive_post input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca
D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia) Index Cx Addr))as Post.
destruct(creation_above a e o w z ev rec Fr Gap Ix0 Iz (fun q H=>High q ltac:(lia)) Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(packet_reservations_trans a w z _ _ _ _ _ _ Pack _).
exact(packet_reservations_trans w en z _ _ _ _ _ _ (packet_reservations_frame w en _ _ _ _ _ _ eq_refl)Pass).
Qed.

Lemma creation_to_deploy_sites input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_named_reads m ev bs tx msg fence first ca ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site args,calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(creation_live_to_nonce input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(named_reads_from_sender input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(creation_warm_live a e o m ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_live input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End Qz30bc.

Module Qz30bd.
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
Import Qz2f05 Qz2e9 Qz235d Qz234b Qz22cc Qz235e Qz1a70 Qzd Qzb Qz2f16 Qz45e Qz96 Qz136 Qzd9f Qz11a8 Qz2ef2 Qz1e Qze13 Qz2f2a Qz7ca Qz1d0 Qzf Qz15.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_key_after_alive input ctxt s0 k lower (s z:S) b ls rt val ev bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->w2n sponge_frontier<=w2n bs ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
created_key s bs tx msg fence first ca ->has_word s(strlit "contract_address")ca ->
storage_key_order bs tx ->active_child s ev ->
Qz1d0.entry_call s(strlit "is_account_alive")Qz234b.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
let q:=set_var(strlit "alive")val(set_locals(locals s)z) in
active_child q ev /\lookup_indexes q bs pl rows n bo arr tx log builder msg fence first /\
created_key q bs tx msg fence first ca /\has_word q(strlit "contract_address")ca.
Proof.
intros D start U P At M Floor Ix Created K Order Ev (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz234b.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(created_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & _).
pose proof(created_key_keep en z bs tx msg fence first ca Pass
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
split.
- change(active_child z ev);unfold active_child.
rewrite(is_account_alive_frame_keys en z _ (proj1 M) Run _ (or_introl eq_refl));exact Ev.
- refine(conj(lookup_indexes_frame z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(created_key_keep z q bs tx msg fence first ca(preserve_reservations_frame z q _ _ _ _ _ eq_refl)Cz)_)).
unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Lemma creation_gas_key (s t:S) ev bs pl rows n bo arr tx log builder msg fence first ca:
frame_record ev ->active_child s ev ->gas_step s t ev ->gas_locals s t ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
created_key s bs tx msg fence first ca ->has_word s(strlit "contract_address")ca ->
created_key t bs tx msg fence first ca /\has_word t(strlit "contract_address")ca.
Proof.
intros Fr Act (G & D & B & W) Names Ix Created K.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
split;[exact(created_key_regions s t bs tx msg fence first ca Pass Created)|].
unfold has_word;rewrite Names by(left;reflexivity);exact K.
Qed.
End Qz30bd.

Module Qz30be.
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
Import Qzd80 Qz2367 Qz236a Qz236d Qz29c2 Qz1a70 Qz2372 Qz265b Qz2376 Qz2371 Qz1aba Qz1ac6 Qzd Qzb Qz2f17 Qz2f6a Qz45e Qzd9f Qz26 Qz11a8 Qz2ef2 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qzf2c Qza0 Qz205c Qz1e3 Qzf Qz819 Qzf8b Qz15 Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem checks_packet sel input ctxt s0 k (s t:S) ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deploy_checks s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
active_child s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations s t bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory t q=memory s q).
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ split;[exact(packet_reservations_frame s t _ _ _ _ _ _ Eq)|].
intros q _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(table_resident_key_frame s x bs 72 20 key Ex Bk)as Bx.
pose proof(deploy_mark_indexes x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(lookup_indexes_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(create_root_nibble input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite (Ka _ (or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & ws & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold heap_ptr_at in H,HH;rewrite H in HH;injection HH as <-.
destruct(root_window input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia) Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor (N.le_refl _) Spa)as(stop & Out).
destruct(window_indexes a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(lookup_indexes_frame y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib & Pass).
split.
2:{ intros cell High.
rewrite(f_equal memory Et:memory t=memory b),(window_high _ _ _ _ _ _ Out cell High),
(f_equal memory Ea:memory a=memory y),(block_read_mark_high x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark cell),
(f_equal memory Ex:memory x=memory s);[reflexivity|change(w2n heap_limit)with scratchStart;lia]. }
intros X Old.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(join_reservations x bs tx msg fence first O X R
(preserve_reservations_frame s x _ _ _ _ _ Ex X Old))as Joined.
assert(BsO:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(TxO:Both tx 72)by(left;left;right;split;reflexivity).
assert(MsgO:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(deploy_mark_layout x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined BsO TxO MsgO)as(Y & Keep).
pose proof(runtime_subset y bs tx msg fence first X Both Y(fun _ _ I=>or_intror I))as Ry.
split.
- exact(preserve_reservations_frame b t _ _ _ _ _ Et X
(Pass X(preserve_reservations_frame y a _ _ _ _ _ Ea X Ry))).
- intros base len cell Own _ Bound InCell.
assert(Same:memory y cell=memory x cell).
{ apply(Keep cell cell);split;[lia|exists base,len;exact(conj(or_intror Own)InCell)]. }
destruct Ry as(hy & _ & _ & _ & PtrY & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in PtrY;rewrite H in PtrY;injection PtrY as <-.
destruct(Bounds base len Own)as(_ & _ & EndB).
unfold contained_word in InCell.
rewrite(f_equal memory Et:memory t=memory b),(window_low _ _ _ _ _ _ Out cell),
(f_equal memory Ea:memory a=memory y),Same,(f_equal memory Ex:memory x=memory s);[reflexivity|lia|lia].
Qed.
End Qz30be.

Module Qz30bf.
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
Import Qz22cb Qz22cc Qz2367 Qz29c2 Qz1a70 Qzd Qzb Qz2f34 Qz45e Qz1ccf Qzd9f Qz26 Qz11a8 Qz2ef2 Qz1e Qz95b Qze13 Qz2ef Qz2f00 Qz7ca Qz1dd Qz1d0 Qz30be Qz3033 Qzc41 Qz205c Qz1e3 Qzf Qz15.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_post_packet sel input ctxt s0 k (en z:S) ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
active_child en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations en z bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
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
assert(Ax:active_child x ev).
{ change(active_child mid ev);unfold active_child;rewrite(get_account_frame_keys e mid _ Ce Get _ (or_introl eq_refl));exact Act. }
pose proof(get_account_returns_scratch e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(checks_packet sel input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Post) U P Tail ltac:(lia) Ax Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx)as(P2 & High).
pose proof(lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(created_key_reads e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx & Bl).
split.
- pose proof(receipt_getter_packet sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie)as P1.
refine(packet_reservations_trans en e z _ _ _ _ _ _ (packet_reservations_frame en e _ _ _ _ _ _ eq_refl) _).
refine(packet_reservations_trans e mid z _ _ _ _ _ _ P1 _).
refine(packet_reservations_trans mid x z _ _ _ _ _ _ (packet_reservations_frame mid x _ _ _ _ _ _ eq_refl) _).
exact(packet_reservations_trans x last z _ _ _ _ _ _ P2(packet_reservations_frame last z _ _ _ _ _ _ Frame)).
- intros q H;rewrite(f_equal memory Frame:memory z=memory last),(High q H).
exact(readable_account_high input ctxt s0 k e mid value q sp lower bs pl rows n bo arr tx log builder msg fence first
D Root (proj1 Ie)target (or_intror Tx) eq_refl Sp H ltac:(lia) U P Get ltac:(lia)).
Qed.
End Qz30bf.

Module Qz30c0.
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
Import Qz2e9 Qz234c Qz234b Qz22cc Qz29c2 Qz1a70 Qzd Qzb Qz1cc8 Qz2f1a Qz2f6c Qz2f2d Qz2f2c Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qz17d9 Qzda6 Qz200 Qz136 Qz24e Qzd9f Qz483 Qz2ef2 Qz1f46 Qz1e Qz95b Qz959 Qz2ef Qz7ca Qz36b Qz169d Qz30f Qz1d0 Qza0 Qz30bc Qz30bd Qz30bf Qz30af Qz769 Qz1248 Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_deploy_live input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Quiet & Words & Ix & Pack) Enter Body Fl.
assert(Read:creation_read_entry s ev).
{ destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(direct_account_deployable input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_deploy_seed input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz234b.warm_args after_alive_cut)w site x)in L.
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
cbn[Qz234b.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
destruct(deploy_post_packet (fun _ _=>True) input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass & High).
destruct(deploy_post input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_ & Post & _).
destruct(creation_above a e o x z ev rec Fr Gap Ix0 Iz (fun h H=>High h ltac:(lia)) Quiet Words)as(Q & WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
exact(packet_reservations_trans x en z _ _ _ _ _ _ (packet_reservations_frame x en _ _ _ _ _ _ eq_refl)Pass).
Qed.

Lemma creation_to_nonce_sites input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(creation_to_deploy_sites input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_live input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low (path_mapped _ _ _ _ M At) Fr Gap Seed Here).
Qed.
End Qz30c0.

Module Qz30c1.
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
Import Qz2e9 Qz2346 Qz22cc Qz241f Qz29c2 Qz2448 Qz1a70 Qzd6e Qzd Qzb Qz1cc8 Qz2efe Qz2f01 Qz2f08 Qz2f09 Qz2f6d Qz1f43 Qz45e Qz200 Qz136 Qz24e Qz11a8 Qz1f41 Qz1f44 Qz1f46 Qz1e Qz95b Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qz2fa7 Qz30b2 Qz30af Qz1248 Qz1e3 Qzf Qz1d85 Qz1197 Qz1029 Qz15 Qz1a0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma contract_at_live (x:S) child bs pl rows n bo arr tx log builder msg fence first:
contract_for x child msg ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\
exists sender,has_word x(strlit "sender_address")sender /\readable_key bs tx msg fence first x sender.
Proof.
intros(b & pl0 & rows0 & n0 & bo0 & arr0 & t & log0 & builder0 & f & i & ca & sender &
_ & _ & (R0 & _ & Fields & Links) & Name & Key & _ & Floor & _) (R & _ & Reads).
pose proof R as(hp & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fence & Msg & Bound & B & T & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B0 & T0 & _).
rewrite B in B0;injection B0 as <-;rewrite T in T0;injection T0 as <-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
exists sender;split;[exact Name|].
destruct Key as[Sep|(Al & Low & X & (h & old & fresh & warm & P & A & L & G & _ & _ & _ & _ & Tail) & Own)];[now left|right].
unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))).
Qed.

Lemma creation_nonce_live input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal (child & Packet)
site args Here x p ls rt r z Route (Bank & Quiet & Words & Ix & Pack) Enter Body Fl.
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
cbn[Qz2346.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz2448.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz1a70.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qz1f41.qbb o ev rec z).
{ refine(nonce_light input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _ (qbb_data o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))). }
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Bank)))as(sp & Sp & LowSp & Hi).
destruct(indexed_nonce_high input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post & High).
destruct(creation_above a e o x z ev rec Fr Gap Bank Bz (fun q H=>High q ltac:(lia) ltac:(lia)) Quiet Words)as(Q & W).
pose proof(proj1(dispatch_table_bounds input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit (proj1 Tc) J))as Order.
refine(conj Bz(conj Q(conj W(conj(indexed_transfer_lookup z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
refine(packet_reservations_trans x c z _ _ _ _ _ _ (packet_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
exact(indexed_nonce_packet input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End Qz30c1.

Module Qz30c2.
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
Import Qz22cc Qzb Qz1cc8 Qz2f92 Qz1f43 Qz2f64 Qz17d9 Qz200 Qz24e Qz483 Qz1e Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qz2fa7 Qz30c0 Qz30c1 Qz30af Qz2ffa Qz2ffb Qz1248 Qzf Qz15.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_body_to_start input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists m last,reached gc_body en gc_rest2 m /\Q m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last /\
(exists child,contract_for m child msg) /\
(forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation(before_mark sc_mark gc_rest2)m Q site(strlit "increment_nonce")args).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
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
pose proof(creation_nonce_live input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R Body Low M Fr Gap)as Nonce.
destruct(creation_to_nonce_sites input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col (or_introl(conj eq_refl eq_refl)) At Journal (Contract _ _ At (or_introl eq_refl)))
Run Flow)as[Done|(m & last & Visit & Live & Tail & End)].
- now left.
- pose proof(Contract _ _ Visit (or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce gc_rest2 m _ (or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End Qz30c2.

Module Qz30c3.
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
Import Qz29c2 Qz101e Qze07 Qze05 Qzd Qz2f0b Qz157f Qz45f Qz200 Qz136 Qz24e Qz26 Qz1e Qz959 Qz2ef Qz2f29 Qz7ca Qz7d9 Qz30f Qz1d0 Qz30af Qz1248 Qz196e Qz1e3 Qz1a68 Qzf Qz1d85 Qz1029 Qze74 Qz15 Qze06.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_child_live input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route (Ix & Quiet & Words & Idx & Pack) Enter Body Fl.
pose proof(direct_child_message input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz45f.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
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
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia. }
destruct(creation_above a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz & Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx) _ _ Dom Byte Keep)).
+ intros key I;cbn[table_global_keys List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
apply packet_reservations_low;[|intros b _ L;exact(Keep b L)].
intros X R;refine(runtime_tables_heap_frame x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[registered_handler_keys List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz30c3.

Module Qz30c4.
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
Import Qz22cc Qz2e3 Qz143a Qzdaa Qz17f3 Qzb Qz1cc8 Qz2e89 Qz2f92 Qz1f43 Qz2f0d Qz17d9 Qz200 Qz24e Qz483 Qz1c2d Qz487 Qz1d1 Qz1e Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz30c2 Qz30c3 Qz30af Qz2fed Qz30ba Qz30b7 Qz1e3 Qzf Qz15 Qz1c54.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Theorem creation_launch_live input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists h z w last v,reached gc_body en gc_rest2 h /\Q h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\Q w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(creation_body_to_start input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h & z & At & Bank & Rest & Exit & Info & Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->launch_flow v ->Q pre).
{ intros pre v Prefix Good.
refine(creation_checked_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first h pre _ v tail_effect
tail_pointer_check Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(creation_child_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first sc_mark gc_rest2 site args
D U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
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
exact(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first z t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre w Fr Gap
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
End Qz30c4.

Module Qz30c5.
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
Import Qz22cc Qz2412 Qzb Qz1cc8 Qz2f5f Qz2f92 Qz1f43 Qz17d9 Qz200 Qz1f44 Qz1e Qz2ef Qz7ca Qz1d0 Qz3000 Qz30c4 Qz30b0 Qz30af Qz2fee Qz30a3 Qz2fa6 Qz1e3 Qzf Qz15 Qz2f5e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma create_fields_at_start input ctxt s0 k lower (a u e:S) d ev rec tail bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped e ->
w2n rec+104<=w2n ev ->creation_pointer_context d e ev rec ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
(forall w last v,reached frame_dispatch_call a sc_call w ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
launch_handler_fields a last ev rec tail) ->
create_body_fields a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder.
Proof.
intros D start U P Site Handler Body Low Me Gap (_ & _ & Setup) Journal Sender Child
en t r At Run Flow Cells Words Index Pass.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(pre & Exec & Eq).
destruct(Setup pre None Exec Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _ (conj Words(conj Index Pass)))).
intros c q Fr G Cl Hand _;exact(Cells c q Fr G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(creation_launch_live input ctxt s0 k lower a u en e e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link Journal Init Run Flow)
as[(_ & Q & _ & _ & Pack)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ left;exact(conj Q Pack). }
assert(F:create_flow r).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(receipt_child_launch input ctxt s0 k lower a u en h w z ev rec r bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V (proj1(proj1(proj1 Live))) Call Rest F)as Launch.
right;split.
- destruct Cases as[(_ & Ret)|(_ & Err)];auto.
- refine(creation_fields_frame a last t ev rec tail Exit (Child w last v
(reached_trans _ _ _ _ _ _ Rh (reached_trans _ _ _ _ _ _ V Call)) Iw Launch Test _)).
destruct Cases as[(-> & _)|(-> & Err)];auto.
Qed.
End Qz30c5.

Module Qz30c6.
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
Import Qz2448 Qz12c Qz1f43 Qz1b30 Qz17d9 Qz200 Qzfc5 Qz26 Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qza0 Qz30c5 Qz30ae Qz30b0 Qz30af Qz2fee Qz2fff Qz30a3 Qz2fa6 Qz1ba7 Qz1e3 Qzf Qz15 Qz2f5e Qz118b Qz1189 Qz89e Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_handler_from_start root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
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
(forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
forall w last v,reached frame_dispatch_call a sc_call w ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
launch_handler_fields a last ev rec tail) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Child.
refine(creation_packet_handler root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready _).
intros d e t r Kind At Eq Ctx Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj2(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low (proj1 X) Fr Gap Pb Arena (proj1(proj2(proj2 Layout))) Target Link Init Journal Fields Links d e At Eq))as Sender.
refine(creation_after_body root stack l a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r
Nest X Arena Chain Me Flow _).
exact(create_fields_at_start input ctxt s0 k lower a u e d ev rec tail bs pl rows n bo arr tx log msg fence first builder
D U P Site At Body Low Me Gap Ctx Journal Sender (Child d e At Eq)).
Qed.
End Qz30c6.

Module Qz30c7.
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
Import Qz241f Qz29c2 Qz2448 Qz223d Qzd6e Qz12c Qzb Qz2f12 Qz2f14 Qz1f43 Qz1b30 Qz17d9 Qz200 Qzfc5 Qz26 Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qza0 Qz30b1 Qz30b0 Qz30b3 Qz30af Qz30c6 Qz2fee Qz30a3 Qz2fa6 Qz1ba7 Qz1e3 Qzf Qz1d85 Qz15 Qz2f5e Qz118b Qz1189 Qz89e Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_throw_fields root stack tail l input ctxt s0 k lower (a u w last e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
launch_handler_fields a last ev rec tail.
Proof.
intros D start U P Root Rd Body Cut Nest X Arena Chain Journal (Bank & Quiet & Words & Ix & Pack) Launch Run.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(launch_tables_at_live w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:indexed_start_for w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
assert(Any:indexed_start w).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca;auto 8. }
pose proof(proj1(indexed_start_throw_parent input ctxt s0 k lower a u w last e ev rec ex
D U P Root Rd Body Cut Fr Gap Any Bank Run))as Bz.
destruct(indexed_exception_for msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Name) & At & Frame & Pre & Data).
destruct(prelude_frame_tables w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Cms:has_word s(strlit "cm")m)by(unfold has_word;rewrite Name;exact Cm).
assert(CellS:gas_cell s m 32=panSem.Word ca)by(unfold gas_cell;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
pose proof(creation_prelude_packet bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as Step.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as(_ & _ & _ & _ & _ & High).
destruct(executing_scratch_ptr w ev rec(proj1(proj1 Bank)))as(q & Q & Low & Cap).
rewrite Sp in Q;injection Q as <-.
assert(Above:forall p,w2n rec<=w2n p ->memory last p=memory w p).
{ intros p H;rewrite(f_equal fst Data:memory last=memory z),High by lia.
now rewrite(f_equal memory Frame:memory s=memory w). }
pose proof(proj1(creation_above a e e w last ev rec Fr Gap Bank Bz Above Quiet Words))as Cells.
refine(creation_packet_fields a last ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells _).
refine(packet_reservations_trans a w last _ _ _ _ _ _ Pack _).
refine(packet_reservations_trans w s last _ _ _ _ _ _ (packet_reservations_frame w s _ _ _ _ _ _ Frame) _).
refine(packet_reservations_trans s z last _ _ _ _ _ _ Step _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz & _ & B & _).
intros O R;split;[|intros;now rewrite(f_equal fst Data:memory last=memory z)].
refine(proj1(relocation_data z last bs tx msg fence first Data _ _ O R)).
- now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w).
- now rewrite Bl,B,(f_equal be Frame:be s=be w).
Qed.

Lemma creation_handler_from_normal root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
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
(forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
forall w last,reached frame_dispatch_call a sc_call w ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(None,last) ->
launch_handler_fields a last ev rec tail) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Normal.
refine(creation_handler_from_start root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w last v Hit Live Launch Run [->|(ex & ->)].
- exact(Normal d e At Eq w last Hit Live Launch Run).
- exact(creation_throw_fields root stack tail l input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log builder msg fence first ex
D U P Site Hit Body Low Nest X Arena Chain Journal Live Launch Run).
Qed.
End Qz30c7.

Module Qz30c8.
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
Import Qz22cc Qz241f Qz2439 Qz29c2 Qz2448 Qzd6e Qz12c Qz2d4 Qzb Qz2efe Qz2f12 Qz1f43 Qz1b30 Qz17d9 Qz200 Qz96 Qz136 Qzfc5 Qz26 Qz1f44 Qz2ef2 Qz2efa Qz1e Qz13b8 Qz2ff3 Qz2ef Qz7ca Qzf70 Qz1d0 Qza0 Qz30b1 Qz30b0 Qz30b2 Qz30b3 Qz30af Qz30c7 Qz2fee Qz2ff4 Qz30a3 Qz2fa6 Qz1ba7 Qz1e3 Qzf Qz1d85 Qz15 Qzf05 Qz2f5e Qz118b Qz1189 Qz89e Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_open_live input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->evaluate(sc_call,w)=(None,mid) ->
exists child z last rv,reached frame_dispatch_call a open_target z /\
start_bindings z ev rec child(n2w 2) /\scalar_locals z(strlit "csnap"::resume_args) /\
guest_arenas z /\creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z /\
launch_for z msg /\evaluate(open_target,z)=(Some(panSem.Return rv),last) /\state_frame mid=state_frame last.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal (Bank & Quiet & Words & Ix & Pack) Launch Run.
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
{ pose proof(proj1(dispatch_table_bounds input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path (proj1 T) J))as Order.
refine(conj Iz(conj Q(conj W(conj(indexed_transfer_lookup z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(packet_reservations_trans a w z _ _ _ _ _ _ Pack
(packet_reservations_trans w s z _ _ _ _ _ _ (packet_reservations_frame w s _ _ _ _ _ _ Frame) Step)). }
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

Lemma creation_handler_from_open root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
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
(forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
forall z child last rv,reached frame_dispatch_call a open_target z ->
start_bindings z ev rec child(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
launch_for z msg ->evaluate(open_target,z)=(Some(panSem.Return rv),last) ->
launch_handler_fields a last ev rec tail) ->
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Opened.
refine(creation_handler_from_normal root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w mid Hit Live Launch Run.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(creation_open_live input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Fr Gap Journal Live Launch Run)
as(child & z & last & rv & Vis & Bind & Keys & Ga & Lz & Seed & Test & Exit).
exact(creation_fields_frame a last mid ev rec tail Exit
(Opened d e At Eq z child last rv Vis Bind Keys Ga Lz Seed Test)).
Qed.
End Qz30c8.

Module Qz30c9.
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
Import Qz23ba Qz22cc Qz2440 Qz2452 Qz29d9 Qz29da Qz29db Qz23fd Qz2448 Qz223d Qz1a70 Qz1f5e Qzd77 Qz12c Qzd Qz788 Qz125c Qz12dc Qz13c3 Qz96 Qz136 Qzd9f Qz26 Qz377 Qz1e Qz95b Qz2ef Qz7ca Qz1ee4 Qz1dd Qz1d0 Qza0 Qz1e3 Qzf Qz1197 Qz15 Qz89e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:Qzd77.builder_region).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma receipt_creation_child input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start (function_body guestFn_frame_start)entry ->
relocation_step pre entry bs tx msg fence first ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
Ready final /\relocation_step pre final bs tx msg fence first.
Proof.
intros D start U P R Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(launch_start pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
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
pose proof(relocation_trans pre entry p _ _ _ _ _ Prior (relocation_frame entry p _ _ _ _ _ E))as Initial.
pose proof(launch_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Rel.
refine(launch_prologue pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow Cut _
(launch_dispatch pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz125c.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(relocation_trans pre p t _ _ _ _ _ Initial (Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.

Section Start.
Context (bs pl rows n bo arr tx log:word 64).
Context (builder:Qzd77.builder_region).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Lemma creation_start_packets input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start (function_body guestFn_frame_start)entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Tables entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
relocation_step entry final bs tx msg fence first.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(Id:switch_heap entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Init)))as Fields.
unfold remaining_links;split;apply Fields;cbn[tx_rows List.In];tauto. }
exact(proj2(receipt_creation_child entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr cm sender recipient out
D U P R (relocation_frame entry entry _ _ _ _ _ eq_refl) Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh (conj Init Id) J From To A C)).
Qed.
End Start.
End Qz30c9.

Module Qz30ca.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qz2435 Qz2436 Qz12c Qz2d4 Qzd Qz258 Qzb Qz18e Qz1e Qz789 Qzf70 Qz1d0 Qza0 Qza1 Qzf02 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem creation_packet_site {F} root(start z t:state 64 F) m ev rec ret:
mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")(n2w 2) ->
scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start open_target z ->evaluate(open_target,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(function_body guestFn_frame_open)en /\state_frame en=state_frame z /\
has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 2) /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\frame_link entry cr ev rec(n2w 2)m /\
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof.
intros M Cm Kind Sc Ev Cur Reach Run.
destruct(creation_open_call root start z t m ret (proj1 M) Cm Kind Reach Run)
as(en & opened & frame & ready & Path & Msg & Tag & E & Open & After & B & L & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(frame_open_saved_link en opened ev rec(n2w 2)m frame (proj1 Me) Ee Ce Tag Msg Open)
as(child & cr & -> & Act & C & (Parent & Prev & K & Ptr)).
destruct(frame_open_record_cells en opened ev(n2w 2)m _ Me Ee (ex_intro _ rec Ce) Tag Msg Open)
as(c & r & [= <-] & _ & Cr & Gap & _).
rewrite C in Cr;injection Cr as <-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite B;exact(mapped_preserved _ _ _ _ Open Me)).
assert(Sr:scalar_locals ready(strlit "csnap"::resume_args))by(unfold scalar_locals,has_word;rewrite L;exact Sc).
destruct(creation_resume_marks root start ready t cr ret After Mr ltac:(rewrite G;exact C) Sr Rest)
as(entry & final & out & Site & Mp & Ge & Sp & O & S & A & Links & Other & Call & End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold frame_link.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->gas_cell entry cr j=gas_cell opened cr j).
{ intros j J;rewrite(Links j J);unfold gas_cell;now rewrite W. }
pose proof(Cells 0 (or_introl eq_refl))as Z;unfold gas_cell in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj _(conj Call End)).
intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qz30ca.

Module Qz30cb.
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
Import Qz241f Qz2438 Qz243a Qz2452 Qz2459 Qz2458 Qz2448 Qz223d Qz1a70 Qzd6e Qz12c Qz2d4 Qzb Qz2f12 Qz45e Qz200 Qz96 Qz2d0 Qz136 Qze0d Qz26 Qz1e Qz95b Qz2ef Qz7ca Qzf70 Qz1d0 Qza0 Qz30b1 Qz30af Qz30c9 Qz30ca Qz2fa6 Qz1e3 Qzf Qz819 Qz1d85 Qz15 Qzf05 Qz1a0 Qz209 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_open_memory input ctxt s0 k lower (a u e z last:S) ev rec bs pl rows n bo arr tx log builder msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached frame_dispatch_call a open_target z ->
start_bindings z ev rec m(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
launch_for z msg ->evaluate(open_target,z)=(Some(panSem.Return v),last) ->
relocation_step z last bs tx msg fence first /\
(forall q,w2n rec<=w2n q ->memory last q=memory z q).
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach (_ & Ez & Cz & Cm & Kind) Sc Arena (Bank & _ & _ & Ix & _) Launch Eval.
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
split.
2:{ assert(Mode:readable_start_mode entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr m out
D U P TimeE Entry Act C Fc Bottom Gap Link Mode Call)as(_ & _ & Keep & _).
intros q Hi;rewrite(f_equal fst End:memory last=memory final),Keep;[apply Upper;lia|].
split;[right;lia|intro Eq;rewrite Eq,frame_slot_offset in Hi by lia;lia]. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
pose proof(creation_start_packets bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr m sender ca out
D U P Entry Call TimeE Low Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
refine(relocation_trans z entry last _ _ _ _ _ _ (relocation_trans entry final last _ _ _ _ _ Final (relocation_data final last _ _ _ _ _ End _ _))).
- intros X R;split;[exact(proj1 Switch X(preserve_reservations_frame z op _ _ _ _ _ E X R))|].
intros ptr len Part _ q Cell.
destruct R as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr len Part)as(_ & _ & Roof).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold contained_word in Cell;lia.
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End Qz30cb.

Module Qz30cc.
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
Import Qz1b29 Qz2448 Qz2259 Qz12c Qz1b30 Qz17d9 Qz200 Qz96 Qzfc5 Qz2efa Qz13b8 Qz7ca Qz1d0 Qza0 Qz30b0 Qz30c8 Qz30cb Qz2fee Qz30a3 Qz1ba7 Qzf Qz15 Qz2f5e Qz118b Qz1189 Qz89e Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_packet_complete root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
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
launch_handler_sites op frame_dispatch_call a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links.
refine(creation_handler_from_open root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq z child last rv Reach Bind Sc ArenaZ Live Launch Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(creation_open_memory input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log builder msg fence first child rv
D U P Site Body Low Fr Gap Journal Reach Bind Sc ArenaZ Live Launch Call)as(Move & Above).
destruct Live as(_ & Cells & _ & _ & Pass).
destruct(creation_packet_fields a z ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells Pass)
as((Heap & (lbl & Place & Slot)) & Keep).
refine(conj(conj _ (ex_intro _ lbl _)) _).
- destruct Chain as(owns & R & Chain).
intros p r I b len Seg q Q.
destruct(Chain p r I b len Seg)as(Own & Floor).
rewrite (proj2(Move owns (proj1(Pass owns R))) b len Own Floor q Q).
exact(Heap p r I b len Seg q Q).
- assert(Same:forall i,i<280 ->gas_cell last ev i=gas_cell z ev i).
{ intros i Hi;apply Above.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold bank_placement;rewrite !Same by lia;exact Place|now rewrite Same by lia].
- destruct Arena as(hp & fp & sp & (Hp & _) & _ & Hi & _).
intros q Own High.
destruct(reject_watch_seed a root stack ev rec tail l hp q Nest X Hp Hi Own High)as(Cls & _).
rewrite (Above q (proj1(proj2(proj2 Cls))));exact(Keep q Own High).
Qed.
End Qz30cc.

Module Qz30cd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae5 Qz2f9a Qz209c Qz209e Qz20af Qz2448 Qz1a70 Qz1f71 Qz2fef Qz1b30 Qzda6 Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qz36a Qzfc5 Qzf58 Qz70 Qz2c4 Qz13b8 Qz47f Qz2ec8 Qz7ca Qzeb Qz1928 Qz1d0 Qza0 Qz30cc Qz30a3 Qz2ea4 Qz3020 Qz304b Qz305f Qz3050 Qz3052 Qz1ba7 Qz1e3 Qz1a87 Qzf20 Qzf Qz15 Qz6f Qz11ad Qz2f3e Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Definition packet_create_handler (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first (Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->Aux x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->(w2n b=240 \/w2n b=245) ->guest_arenas a ->
forall ev rec tail root stack l,current_chain x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
launch_handler_sites (w2n b) frame_dispatch_call a a ev rec tail.

Lemma payment_create_handler input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->bb_aw_head start lower ->all_creation103 start lower ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
packet_create_handler start head lower bs tx msg fence first Live (fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x).
Proof.
intros D start U P At AWH Src RootAt Heap x y j Past On Run Next Cut Lx (Keys & Targets) Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
pose proof(buffer_data_transfer x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x Lx)as(owns & RuntimeAtX & RootQuery).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail C Keys Saved).
- refine(receipt_origin_readable head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(target_from_stack head bs msg x ev rec tail Targets C Missing). }
pose proof(readable_target_frame bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_ & Links & W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
destruct Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(CallerLinks bs tx Bs Ts)as(Fields & Rows & _).
refine(creation_packet_complete root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder (w2n op)
D U P Site Lop Body Low Nest X Arena Pb Lay Targ Chain _ _ _ Jname Fields Rows).
- pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(creation_handler_facts input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bank W pc u op
AS NC N1 N2 (fun B=>Skip (proj1 B)) NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit (reached_trans _ _ _ _ _ _ Site Hit) Eq))).
- rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c & cr & r & t & _ & _ & _ & _ & _ & (floor & Access) & L & H).
intros h Ptr.
destruct(rebase_child_rows_to_runtime a bs tx h msg fence first owns c floor r t (preserve_reservations_frame x a bs tx msg fence first eq_refl owns R) Ptr Access L H)
as(A & _ & _ & _ & Ra & _).
exists r;split;[rewrite A,L;apply load_cell_word|exact Ra].
Qed.
End Qz30cd.

Module Qz30ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20af Qz1f71 Qz1b30 Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qz36a Qzfc5 Qzf58 Qz70 Qz13b8 Qz47f Qzeb Qz1928 Qz1d0 Qz30a3 Qz1ba7 Qzf Qz15 Qz6f Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Definition packet_paid_handler (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first (Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->Aux x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->(w2n b=241 \/w2n b=242) ->guest_arenas a ->
forall ev rec tail root stack l,current_chain x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
launch_handler_sites (w2n b) frame_dispatch_call a a ev rec tail.
End Qz30ce.

Module Qz30cf.
Import Qz487 Qz29c2.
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
Import Qz12c Qzd Qz13e3 Qz200 Qz136 Qz2da Qz2fa0 Qz490 Qzfc5 Qz26 Qz483 Qz1f40 Qz1e Qz95b Qz986 Qzfa Qz2ef Qz7ca Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz302a Qz2fe4 Qz3021 Qz432 Qz279 Qz1ba7 Qz1b21 Qz1e3 Qzf20 Qzf Qz819 Qz15 Qz11ad Qzaf Qz9b.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma quiet_heap_word input ctxt s0 k lower (a u h y:S) f ev rec result bs tx msg fence first owns (q:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
reached frame_dispatch_call a(function_body f)h ->state_frame h=state_frame a ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_tables_owning a bs tx msg fence first owns ->
w2n bs<=w2n q ->allocated_through (w2n q+8)(globals a) ->
(forall pre rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->
launch_flow rr ->launch_cell h ev rec q 0 pre) ->
evaluate(function_body f,h)=(result,y) ->finish_or_error result ->
memory y q=memory a q.
Proof.
intros D start U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R Floor Alloc Writer Run Good.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(path_mapped _ _ _ _ Ma Hit)as Mh.
assert(MG:memory_globals h=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas h).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
assert(Loc:launch_location ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);destruct Alloc as(hp & _ & Bound & Hi).
change(w2n heap_limit)with scratchStart in Hi;lia. }
enough(Keep:gas_cell y q 0=gas_cell h q 0).
{ unfold gas_cell in Keep;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep;exact Keep. }
refine(quiet_handler_after_prefix q 0 start h y f ev rec result Kind(proj1 M)
(reached_trans _ _ _ _ _ _ Site Hit)Mh Fr Gap Loc Writer(executing_stack_data a h ev rec MG Ex)
(buffer_data_transfer a h ev MG Pb)Ah Run Good _).
intros en mid flag Inner Live Quiet Eval Flow.
pose proof(reached_trans _ _ _ _ _ _ Hit Inner)as At.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(generic_exit_pointer_at q 0 en mid h ev rec flag Me Fr Loc Gap Live Eval Flow).
intros ->.
destruct(proj2(generic_publication_records input ctxt s0 k lower en mid ev rec D
(reached_trans _ _ _ _ _ _ Site At)Me (proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet) U P
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Eval))Eval))
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & Words & _).
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a (proj1 Ma) Site (ex_intro _ f(ex_intro _ h(conj Kind(conj Hit Inner)))) bs tx msg fence first owns R q Floor Alloc).
Qed.

Lemma quiet_heap_packet input ctxt s0 k lower (a u:S) op ev rec tail bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
let body:=function_body(opcode_decl op) in
(forall h,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->
forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
preserves_invocation(started_prefix body)h(rjbL h ev rec)site name args) ->
(forall h,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->
forall pre rr,evaluate(started_prefix body,h)=(rr,pre) ->launch_flow rr ->
packet_reservations a pre bs tx msg fence first (fun b len=>exists p z,List.In(p,z)((ev,rec)::tail) /\relocated_segment a p b len)) ->
forall h y r,reached frame_dispatch_call a body h ->state_frame h=state_frame a ->evaluate(body,h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,relocated_segment a p b len ->
forall q,contained_word b len q ->memory y q=memory a q.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Pb Arena (owns & R & Chain) body Bank Heap h y r Hit Eq Run Flow p z InP b len Seg q InQ.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
destruct(Chain p z InP b len Seg)as(Own & Floor).
pose proof R as(hp & _ & _ & _ & Hp & _ & Lim & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo & Hi).
assert(Through:allocated_through (w2n q+8)(globals a))by(exists hp;split;[exact Hp|lia]).
refine(quiet_heap_word input ctxt s0 k lower a u h y _ ev rec r bs tx msg fence first owns q
D U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R ltac:(lia) Through _ Run _).
- intros pre rr Pre FlowP.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(f_equal(@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals a)as MG.
split.
+ refine(light_launch_prefix_keep start h pre h _ ev rec rr Kind(proj1 M)Root (path_mapped _ _ _ _ M Root)
Fr Gap (Bank h Hit Eq) _ Pre FlowP).
refine(conj(conj(executing_stack_data a h ev rec MG Ex)(fun _ _=>eq_refl))
(conj(buffer_data_transfer a h ev MG Pb)_)).
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena.
+ unfold gas_cell;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj2(Heap h Hit Eq pre rr Pre FlowP owns R)b len q Own
(ex_intro _ p(ex_intro _ z(conj InP Seg))) Floor InQ).
- destruct Flow as[(v & ->)|(err & ->)];[exact Logic.I|reflexivity].
Qed.
End Qz30cf.

Module Qz30d0.
Import Qz483.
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
Import Qzd Qzfa2 Qze93 Qz2f0e Qz200 Qz136 Qz24e Qz26 Qz2ef4 Qz2ef5 Qz1f40 Qz1f46 Qz1e Qz2ef Qz7ca Qz2f0f Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz15 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Lemma read_record_anch input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL o ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(light_read_anch input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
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
+ exact(ext_read_above_record input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap (conj(proj1 Ien)(proj1(proj2 Ien))) RM Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(price_above_record input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.
End Qz30d0.

Module Qz30d1.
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
Import Qz1725 Qz2c1 Qz12c Qzd Qzb Qzf24 Qzda6 Qz136 Qz483 Qz1f41 Qz1f44 Qz1f46 Qz1e Qzfa Qz2ef Qz36b Qz30f Qz1d0 Qza0 Qz769 Qz822 Qzf Qza12 Qz190 Qz12b Qz1a0 Qz1e2 Qze32 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem warm_address_record {F}(s t o:state 64 F) ev rec r hp addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n heap_limit<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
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
Lemma warm_inv_record {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->Qz1d0.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
Qz1d0.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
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
- exact(warm_address_record(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End Qz30d1.

Module Qz30d2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf1f Qzd Qzf81 Qz157f Qz2f3f Qz2f26 Qz13e3 Qz200 Qz136 Qz2da Qz11e8 Qz483 Qz208d Qz2efa Qz1f40 Qz1f46 Qz1e Qz95b Qz986 Qz7ca Qz30f Qz1d0 Qza0 Qza1 Qz30d0 Qz30d1 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz2092 Qz209b Qz1ae9 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma early_record_writer input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->launch_fn op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL x ev rec x ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here
x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(started_prefix(function_body f0))e site x ->
Qz1d0.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(early_handler_warm a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter). }
split.
- exact(warm_inv_anch input ctxt s0 k lower a u e x0 ev rec started_mark _ site args D U Saved Site Rd DRun Low Fe Gap Here Seeds
x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
- exact(warm_inv_record _ e x0 ev rec site args M Fe Gap Here Seeds
x0 p0 ls0 rt0 r0 z0 At0 (conj(proj1 I0)(proj1(proj2 I0))) Enter0 Run0 Fl0). }
destruct Layout as(Floor & Order & Ix & Handles).
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
refine(read_record_anch input ctxt s0 k lower a u e x0 ev rec started_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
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
End Qz30d2.

Module Qz30d3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz2255 Qz192f Qz12c Qzd Qz157f Qz362 Qzfaa Qz96 Qz136 Qz2da Qzfc5 Qz1bd3 Qz483 Qz1c07 Qz487 Qz1e Qz986 Qz1c25 Qz2ef Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz30a5 Qz279 Qzf Qz15 Qz11ad Qz1e2 Qzaf.
Import Qz30a9 Qz29c2 Qz29c6 Qz29c9 Qz2331 Qz21e1 Qz21e2 Qz260d Qzb4 Qz13e3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma setup_reservations (start s h pre:S) f0 ev rec r bs tx msg fence first sel:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped start ->reached Qz15.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->
let Layout:=fun y=>packet_reservations s y bs tx msg fence first sel in
(forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
forall x p ls rt out z,reached(started_prefix(function_body f0))h site x ->
scratch_watch s ev rec (ev+n2w 112)%w x ->Layout x ->
Qz1d0.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->finish_or_error out ->
scratch_watch s ev rec (ev+n2w 112)%w z /\Layout z) ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas h).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,Qz21dd.preserves_regions s y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qzb4.offset_equal in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx
(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0)))). }
refine(proj2(proj1(setup_prefix_watch s ev ev ev ev ev ev rec a Fr Gap Cls Hand
Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At (((_ & Watch) & Lx) & B & A) Enter Eval Good.
assert(Keep:scratch_watch s ev rec a z /\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Site At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(expand_scratch_watch start x z s site' ev rec args p ls rt out a (proj1 M)Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx (launch_expand_packet sel start x z ev rec site' args p ls rt out bs tx msg fence first
(proj1 M)Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good)).
- exact(Writers site name args W Ne Here x p ls rt out z At
(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell))
(packet_reservations_frame s h _ _ _ _ _ sel Eq))
(conj(buffer_data_transfer s h ev MG Buf)Ah)).
Qed.
End Qz30d3.

Module Qz30d4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz116d Qz1d87 Qz21dd Qz21df Qz223c Qzd77 Qzd Qzb Qz13e3 Qz1d8f Qz1d90 Qz45e Qz26 Qzd6c Qz11a8 Qz116b Qz1e Qz95b Qze13 Qz2ef Qz7ca Qz1d0 Qz1170 Qzf2c Qza0 Qz1e3 Qzd81 Qzf Qz15 Qza01 Qz1e2 Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz29ca Qz29cb Qz29c2 Qz2250 Qz1183 Qz1186.
Import Qz29cc.
Theorem receipt_ext_packet sel input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd77.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
packet_reservations ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run.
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
pose proof(launch_account_packet sel input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1e3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(packet_reservations_trans ex en z _ _ _ _ _ sel (packet_reservations_frame ex en _ _ _ _ _ _ eq_refl) CacheZ)as PostZ.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1e3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(packet_after_frame ex last1 ef bs tx msg fence first sel Ft1).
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
pose proof(launch_code_packet sel en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order) Me2 Sk Body2)as Keep.
pose proof(packet_reservations_trans ex en2 z2 _ _ _ _ _ sel (packet_after_frame ex z en2 _ _ _ _ _ sel eq_refl PostZ) Keep)as Cache2.
apply(packet_after_frame ex last2 last1 bs tx msg fence first sel Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(packet_after_frame ex u2 last2 bs tx msg fence first sel Final(packet_after_frame ex z2 u2 bs tx msg fence first sel eq_refl Cache2)).
Qed.
End Qz30d4.

Module Qz30d5.
Import Qz1d85.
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
Import Qz25cd Qz2270 Qzd77 Qz12c Qzd Qzb Qzfa2 Qz2f0e Qz45e Qz96 Qz136 Qz26 Qz11a8 Qz208d Qz1f44 Qz2ef3 Qz2ef4 Qz1f40 Qz11ca Qz1e Qz95b Qze13 Qz2ef Qz7ca Qz1d0 Qz1170 Qzf2c Qz980 Qz1e3 Qzd81 Qzf Qz15.
Import Qz30d4 Qz29c2 Qz29c9 Qz29c6 Qz21e1 Qz116d Qzd6c Qz116b Qza01.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Theorem receipt_price_packet sel input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd77.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(cost_program)ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
packet_reservations ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

refine(proj2(price_suffix ex ef v (fun y=>rjbL o ev rec y /\packet_reservations ex y bs tx msg fence first sel) Mx Run _
(fun x X=>proj2(proj2(proj1 X))) _ _)).
{ intros x y E Dom B (Bx & Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
refine(packet_reservations_trans ex x y _ _ _ _ _ sel Fx(refund_reservations x y _ _ _ _ _ sel (refund_memory x y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step (Bx & Fx);split;[exact(fresh_light x y o ev rec Fe Gap Step Bx)|].
exact(packet_reservations_trans ex x y _ _ _ _ _ sel Fx(launch_fresh_packet sel x y bs tx msg fence first Step)). }
intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data o ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
2:{ refine(packet_reservations_trans ex en z _ _ _ _ _ sel (packet_reservations_frame ex en _ _ _ _ _ sel eq_refl) _).
exact(receipt_ext_packet sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge (runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(linked_cache_state_frame ex en _ _ eq_refl Cache)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body). }
exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Qz30d5.

Module Qz30d6.
Import Qz483.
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
Import Qzd Qzfa2 Qze93 Qz2f0e Qz200 Qz136 Qz24e Qz26 Qz2ef4 Qz2ef5 Qz1f40 Qz1f46 Qz1e Qz2ef Qz7ca Qz2f0f Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz15 Qz1e2.
Import Qz2ef7 Qz29c2 Qz30d4 Qz30d5 Qza01 Qzd6c Qza0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Lemma read_packet_anch sel input ctxt s0 k lower(a u e o:S) ev rec mark body site f args bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x f args p ls rt ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(target & Floor & Order & (RM & Cache & Idx) & Addr & Key).
refine(packet_reservations_trans x en z _ _ _ _ _ sel (packet_reservations_frame x en _ _ _ _ _ _ eq_refl) _).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(receipt_ext_packet sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor RM Cache Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(receipt_price_packet sel input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Cache Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.
End Qz30d6.

Module Qz30d7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz238a Qzfa9 Qzd77 Qzf81 Qzb Qzfa6 Qzfa5 Qzfa2 Qz197 Qz2f26 Qz136 Qz459 Qz1e Qz2ef Qzfa4 Qzfa8 Qz1d0 Qza0 Qza1 Qz769 Qzf98 Qzf Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Key.
Context (ev rec root bs pl rows n bo arr tx log:word 64) (builder:builder_region) (msg fence first:word 64).
Local Abbreviation LiveAt:=(fun t:S=>message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first).
Hypotheses (Fr:frame_record ev)(Root:frame_record root)(Geo:root=ev \/w2n ev+280<=w2n root).
Lemma delegated_gate_relative (g x:S) val:LiveAt g ->
mapped g ->priced_address g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached delegation_gate g delegated_warm x ->exists key,has_word x(strlit "code_address")key /\warm_relative_key x(load_table(memory x)ev 168)key.
Proof.
intros Live M Priced Dl Project At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold delegation_gate in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other & ->)|(key & fee & R & Rel)];
[injection Eq as <-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as <-]
end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_ & Run).

destruct(delegation_charge_key g x ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Rel Run)as(_ & K & Loc).
exists key;split;[|exact K];unfold has_word;rewrite Loc;exact Word.
Qed.

Lemma delegated_binding_relative suffix (mid x:S) val:LiveAt mid ->
below_binding suffix=true ->suffix<>delegated_warm ->mapped mid ->priced_address mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price suffix) mid delegated_warm x ->exists key,has_word x(strlit "code_address")key /\warm_relative_key x(load_table(memory x)ev 168)key.
Proof.
intros Live Checked Ne M Placed Dl At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & u & E & R)];[discriminate Bad|].
inversion E;subst.
- refine(delegated_gate_relative g x val (message_setup_same mid g ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live) M (priced_address_data mid g ev val eq_refl Placed) Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as <- end;apply bind_same.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>pose proof(mapped_preserved _ _ _ _ Run (M:mapped g))as Mu end.
destruct(only_binding _ _ _ _ Checked Mu R eq_refl)as(Bad & _).
exact(False_rect _ (Ne(eq_sym Bad))).
Qed.

End Key.
Lemma priced_relative suffix main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
below_binding suffix=true ->suffix<>delegated_warm ->
mapped start ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup main start P ->
reached main start(price_and_warm name suffix)s ->P s ->
reached(price_and_warm name suffix)s delegated_warm x ->
exists key,has_word x(strlit "code_address")key /\warm_relative_key x(load_table(memory x)ev 168)key.
Proof.
intros Checked Ne M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz1d0.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *.
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244 (or_introl eq_refl))) (Ms:mapped en) Tail eq_refl)as(Bad & _);discriminate Bad.
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(delegation_returns_placed_address en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root (Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
pose proof(delegation_from_code en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root (Same s en eq_refl Live) Call Inner)as Post;
refine(delegated_binding_relative ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo suffix mid x rv (Same z mid eq_refl Post) Checked Ne (mapped_preserved _ _ _ _ Call Ms)(priced_address_data z mid ev rv eq_refl Placed) _ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz30d7.

Module Qz30d8.
Import Qzfa9.
Import Qz238a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz29cd Qz29c2 Qz2388 Qz226a Qz2269 Qz2093 Qzf1f Qzd Qzf81 Qz2f24 Qzfa6 Qz2f26 Qz2f25 Qz13e3 Qz200 Qz136 Qz483 Qz1f46 Qz1e Qz986 Qzf9d Qz2091 Qz2ef Qz1cf4 Qz30f Qz1d0 Qza0 Qz30d7 Qz279 Qzd81 Qzf Qzf85 Qz1e2 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem quiet_warm_packet sel (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->launch_fn op=f0 ->
mapped e ->state_frame e=state_frame(dispatch_entry s(n2w op)) ->
frame_record ev ->executing_stack_state s ev rec ->guest_arenas s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->
inner_read_setup (setup_prefix op)z P) ->
forall site x args p ls rt,reached(started_prefix(function_body f0))e site x ->calls_here site(strlit "warm_address")args ->
Qz1d0.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
packet_reservations x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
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
assert(Word:setup_key (set_locals ls(dec_clock x)) ev).
{ destruct(wmark(masked_operand_name op)site)eqn:Mk.
- apply wmark_shape in Mk;subst site;destruct Here as(_ & <-).
apply(setup_masked_key x ev ls Fe (proj1 Px));exact(warm_actual_operand x _ _ p ls rt (path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(remaining_warm_site op e x site args Op M At Here Mk)as(-> & ->).
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (price_setup_route op Op)
z x delegated_warm (proj1 Mz) Rs eq_refl)as(mid & Price & Tail).
destruct(early_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz price_site price_descendants price_spine_checked(early_price_check op Op) _ mid Price eq_refl)as(Pm & _).
destruct(priced_relative (lookup_tail op) _ z mid x (masked_operand_name op) ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(binding_checks op Op))) ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad) Mz Fe Fe (or_introl eq_refl)Code Price Pm Tail)as(key & Word & Rel).
exists key;split;[|exact Rel];exact(warm_actual_operand x _ key p ls rt (path_mapped _ _ _ _ Mz Rs)Word Enter). }

destruct Word as(addr & Addr & Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in *.
exact(packet_reservations_trans x en t _ _ _ _ _ sel (packet_reservations_frame x en _ _ _ _ _ sel eq_refl)
(launch_warm_packet sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx
(message_setup_same x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px) Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End Qz30d8.

Module Qz30d9.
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

Import Qz29c2 Qzf1f Qz12c Qzd Qz157f Qz2f3f Qz13e3 Qz200 Qz96 Qz136 Qz11e8 Qz490 Qzfc5 Qz26 Qzd6c Qz2f40 Qz487 Qz2efa Qz1f40 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz30d2 Qz30d3 Qz30d6 Qz30d8 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qza01 Qz2092 Qz209b Qz1ae9 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_setup_reservations sel input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall pre r,evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->packet_reservations a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:launch_fn op=opcode_decl op)by(destruct Lop as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(setup_reservations start a h pre _ ev rec r bs tx msg fence first sel Kind M Root Eq Fr Gap Ex Pb Arena _ Run Flow).
intros site f args W Ne Here x p ls rt out z At ((Sx & Bank & Cell) & Bx & Ax) Lx Enter Eval Good.
assert(Above:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(early_record_writer input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz & _) & Bz & Az) & Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ Above)Cell)]].
assert(B:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply Keep.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
refine(packet_reservations_trans a x z _ _ _ _ _ sel Lx _).
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(quiet_warm_packet sel a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter out z Eval Good). }
destruct Lay as(Floor & Order & Ind & Handles).
pose proof(handler_setup_writer f W Ne Nw)as Ty.
refine(read_packet_anch sel input ctxt s0 k lower a u h x ev rec started_mark _ site f args bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Fr Gap Here Ty _ x p ls rt out z At Ix Enter Eval Good).
intros y py ly rty AtY EntY.
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
rewrite <-Lf in AtY,Root,Cbk.
refine(fixed_early_handler_seed input ctxt s0 k lower op h y ev rec bs pl rows n bo arr tx log builder msg fence first site f args py ly rty
D U P Lop Mh Fr Floor Order J Cbk Root AtY _ Ty Here EntY).
rewrite <-Lf in Hit.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit AtY Here)as(q' & Reach & _).
destruct(evaluate(q',y))as[rr zz]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz30d9.

Module Qz30da.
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

Import Qzf1f Qz12c Qzd Qz13e3 Qz200 Qz96 Qz136 Qz490 Qzfc5 Qz26 Qz2f40 Qz487 Qz2efa Qz1f40 Qz1e Qz2ef Qz7ca Qz1d0 Qza0 Qz30a5 Qz30d2 Qz30a9 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz2092 Qz1ae9 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_setup_cells input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall pre r,evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->quiet_cells a pre ev.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:launch_fn op=opcode_decl op)by(destruct Lop as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(setup_cells start a h pre _ ev r Kind M Root Eq Pb Arena _ Run Flow).
intros rec' q _ _ (_ & _ & Above & _) _ C site f args W Ne Here x p ls rt out z At
((Sx & Bank & Cell) & Bx & Ax) Enter Eval Good.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 C))))as R'.
rewrite R in R';injection R' as <-.
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(early_record_writer input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz & _) & Bz & Az) & Keep).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep q Above)Cell)]].
assert(B:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply Keep.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
Qed.
End Qz30da.

Module Qz30db.
Import Qz30d9 Qz1ae5 Qz2ec8 Qzf2c Qz29c2.
Import Qz30cf Qz30da Qz1ba7.
Import Qz30a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz209c BBCopy Qz20af Qz1f71 Qz1b30 Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qzfc5 Qz30c Qz121d Qz13d6 Qzf58 Qz70 Qz2c4 Qz13b8 Qz47f Qz7ca Qzeb Qz1928 Qz1d0 Qz30a3 Qz30a4 Qzf Qz15 Qz6f Qz11ad Qz2f3e Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Definition packet_quiet_handler (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->(w2n b=244 \/w2n b=250) ->guest_arenas a ->
forall ev rec tail root stack l,xinv ev rec tail l a ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
launch_handler_sites (w2n b) frame_dispatch_call a a ev rec tail.

Lemma payment_quiet_handler input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first(dec_clock x) /\live_lookup_core(dec_clock x)) ->
packet_quiet_handler start head lower bs tx msg fence first Live.
Proof.
intros D start U P RootAt x y j Past On Run Next Cut Lx Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l X Nest Buf Chain.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
pose proof(buffer_data_transfer x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx)as(AW & Core).
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(quiet_packet_handler tail input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 _).
intros Room Writers.
refine(quiet_packet_from_cells input ctxt s0 k lower a u (w2n op) ev rec root stack tail l
D U P Site Body Low Lop Nest X Arena Room _).
split.
- exact(quiet_setup_cells input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
- exact(quiet_heap_packet input ctxt s0 k lower a u (w2n op) ev rec tail bs tx msg fence first
D U P Site Body Low Lop Fr Gap Ex Pb Arena Chain Writers
(quiet_setup_reservations _ input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2)).
Qed.
End Qz30db.

Module Qz30dc.
Import Qz2088.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz2faa BBCopy Qz20af Qz1f71 Qz45f Qz13e3 Qz200 Qz274 Qz206 Qz207 Qz2019 Qz203 Qzc4 Qz36a Qzfc5 Qz26 Qz1f41 Qz2f9c Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz47f Qz7ca Qzeb Qz1928 Qz1dd Qz30f Qz1d0 Qz301f Qz304a Qz3020 Qz1e3 Qzf Qz15 Qz6f Qz2fc9 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Definition packet_launch_route (start head:state 64 HostMemory.HostMemory) lower:=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->List.In(w2n b)launch_bytes ->guest_arenas a ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state x ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
banked_buffer_head start y /\(qbb a ev rec u \/child_publication start a a u ev rec tail lower).

Lemma packet_launch_route_at input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
published_launches start lower ->bb_disp_res4 start lower /\payment_rejected start lower ->packet_launch_route start head lower.
Proof.
intros D start U P At Launch (Disp & Reject) x y j Past On Run Next Cut Bank W pc u b a Pc Site Fetch Body NC End No Writer I Arena ev rec tail root stack Chain L Nest Buf.
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[INo _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qz1e3.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
split;[exact(Disp head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)|].
destruct(classic(payment_launch_at a u(w2n b)))as[Success|Not].
2:{ left;destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec(executing_stack_data x a ev rec eq_refl L)Buf Fr Gap). }
destruct Success as(_ & L44 & L42 & L41 & LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x))).
{ intros([Q|Q] & C);[|exact(NCp(conj Q C))].
rewrite <-Q in I;cbn in I;do 6 (destruct I as[I|I];[discriminate I|]);exact I. }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain (executing_stack_data x a ev rec eq_refl L) Nest Buf)as Pub.
destruct Pub as[Keep|(Published & Kind)];[now left|now right].
Qed.
End Qz30dc.

Module Qz30dd.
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
Import Qzf76 Qz21dd Qz2262 Qz21d1 Qz207c Qz13e7 Qz13e2 Qz1b30 Qz1f6e Qz96 Qz136 Qz36a Qzd9f Qz1f41 Qz2f9c Qz13b8 Qz1b17 Qz1c59 Qz1b27 Qza0 Qz2ec4 Qz2eec Qz2ec3 Qz2ec5 Qz2ec2 Qzf Qz352 Qz363 Qz1b1f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A successful launch adds a child with scratch-only storage. Rejection
   leaves the same chain. Both paths keep the parent packet headers. *)
Theorem launch_packet_carry (start s t:S) lower ev rec tail root stack (Q:word 64->N->Prop):
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->receipt_order s ->packet_segments s Q ->
(qbb s ev rec t \/child_publication start s s t ev rec tail lower) ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~active_child t ev ->~packet_loss_shape t) ->
receipt_order t /\packet_segments t Q.
Proof.
intros C N (Act & Full & _) Old Seg Route Cells Fresh.
assert(Obs:observed_equal s t ev rec)by(destruct Route as[((St & H) & _)|(H & _)];exact H).
destruct(nested_frame_geometry _ _ _ N)as(((Low & Roof & Room) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fr:frame_record ev)by exact(conj Low(conj Roof Room)).
assert(Back:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len).
{ intros p r [Pair|I].
- injection Pair as <- <-;exact(packet_headers_preserved s t ev rec Fr Act Cells).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fp).
exact(parked_allocations_high s t ev p r High Fp Above (Full p r I)). }
assert(Prior:packet_order t ((ev,rec)::tail)).
{ refine(packet_order_back s t _ (Old ev rec tail C) _ Back).
intros p r [Pair|I].
- injection Pair as <- <-.
exact(ample_headers s (set_globals(globals s)t) ev rec (proj1 C)(proj1 C) Fr Act Cells).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fp).
exact(ample_parked s t ev p r High Fp Above (Full p r I)). }
assert(P:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,packet_allocations t p b len ->Q b len).
{ intros p r I b len Item;exact(Seg ev rec tail C p r I b len(Back p r I b len Item)). }
enough(Both:forall e top rest,current_chain t e top rest ->packet_order t ((e,top)::rest) /\
forall p r,List.In(p,r)((e,top)::rest) ->forall b len,packet_allocations t p b len ->Q b len).
{ split;intros e top rest K;[exact(proj1(Both e top rest K))|exact(proj2(Both e top rest K))]. }
intros e top rest (E & R & Chain).
destruct Route as[((((Et & Ct & _) & _) & _) & _) | (_ & _ & _ & child & fresh & kind & msg & Et & Ct & _ & _ & Below & NZ & Link & _)].
- unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
exact(conj Prior P).
- assert(Diff:~active_child t ev).
{ unfold active_child in *;intro A;rewrite Et in A;injection A as <-;lia. }
assert(Empty:forall b len,~packet_allocations t child b len).
{ intros b len A;apply(Fresh Diff);exists child;split;[exact Et|left;exists b,len;exact A]. }
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t child fresh _ (spill_child t child fresh ev rec kind msg _ NZ Link Sp) _ Chain)as Eq.
injection Eq as <-.
split.
+ split;[|split;[exact Prior|intros b len A;exfalso;exact(Empty b len A)]].
intros l d A B K;apply(Fresh Diff);exists child;split;[exact Et|right;exists l,d;auto].
+ intros p r [Pair|I];[injection Pair as <- <-;intros b len A;exfalso;exact(Empty b len A)|exact(P p r I)].
Qed.

Lemma launch_packet_post (start x a u y:S) lower root stack ev rec tail l bs tx msg fence first:
state_frame a=state_frame x ->state_frame y=state_frame u ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l a ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
preserves_regions a u bs tx msg fence first ->
(qbb a ev rec u \/child_publication start a a u ev rec tail lower) ->
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
(~active_child u ev ->~packet_loss_shape u) ->
receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros Begin End Chain Nest (_ & Pack & _) Floor Own Order Move Route Cells Fresh.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E,R.
exact(conj E(conj R(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
assert(Carry:forall Q:word 64->N->Prop,packet_segments a Q ->receipt_order u /\packet_segments u Q).
{ intros Q Old;exact(launch_packet_carry start a u lower ev rec tail root stack Q C Nest Pack
(receipt_order_frame x a Begin Order) Old Route Cells Fresh). }
destruct(Carry (above_message msg)(packet_stack_frame x a msg Begin Floor))as(O & F).
split;[exact(packet_stack_frame u y msg End F)|].
split;[|exact(receipt_order_frame u y End O)].
exact(packet_owner_frame u y bs tx msg fence first End
(packet_owner_move a u bs tx msg fence first (packet_owner_frame x a bs tx msg fence first Begin Own)
Move (fun Q Old=>proj2(Carry Q Old)))).
Qed.
End Qz30dd.

Module Qz30de.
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
Import Qzd80 Qz84d Qz84b Qz1210 Qzc45 Qzdff Qzd81 Qz1a68 Qzf20 Qz1a0 Qzd7b Qz89e Qz9b.
Open Scope N_scope.

Import alignment.

(* Keep the original reservations and admit every sufficiently large
   new interval between the two heap cursors. Table segments are still
   bounded by the old cursor, even when a log vector has moved. *)
Definition grown_regions (owns:word 64->N->Prop) (hp stop b:word 64) (len:N):=
owns b len \/(w2n hp<=w2n b /\24<=len /\w2n b+len<=w2n stop).

Theorem reserve_layout_growth {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first (grown_regions owns hp stop).
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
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
* split.
-- assert(Post:reusable_instance_group t stop owns ((old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto. }
split;[|exact(proj2 Post)].
intros r I;destruct(proj1 Post r I)as(Ready & Apart).
split;[exact Ready|].
intros b len c k [Before|(Low & _)] Seg.
++ exact(Apart b len c k Before Seg).
++ right;pose proof(ready_segments_below s hp r c k (proj1(proj1 Gr r I)) Seg);lia.
-- split;[exact Unique|intros b len [O|Fresh]].
++ specialize(Bounds b len O);lia.
++ lia.
Qed.
End Qz30de.

Module Qz30df.
Import Qzf20.
Import Qz2ec3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2faa BBCopy Qz20cb Qz20ce Qz20d3 Qz239b Qz1a70 Qz1f6b Qz12c Qz13e7 Qz1b30 Qzda6 Qz200 Qz36a Qzfc5 Qz1e Qz13b8 Qz2ef Qz1c59 Qz1c5b Qz1d0 Qza0 Qza1 Qz30de Qz2ec4 Qz2eec Qz2ec5 Qz2ec2 Qz1ba7 Qz1b21 Qzf Qz15 Qz1a0 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma log_packet_segments (a u:S) ev rec tail l hp stop root stack (Q:word 64->N->Prop):
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l a ->observed_equal a u ev rec ->heap_ptr_at u stop ->
log_range_origin a u ev rec tail l hp ->gas_cell a l 16<>panSem.Word(n2w 1) ->
packet_segments a Q ->packet_segments u (grown_regions Q hp stop).
Proof.
intros C N (_ & (_ & Tl & _) & _ & L) Obs Ptr
((St & _ & _ & Slot) & Back & top & Top & Origin) Big Old.
unfold heap_ptr_at in Ptr,Top;rewrite Ptr in Top;injection Top as <-.
refine(packet_survivor a u ev rec tail root stack _ C N Tl _ (proj1 St) Obs _).
- intros e t rest Chain p r I b len Item;left;exact(Old e t rest Chain p r I b len Item).
- intros b len [Del|(l0 & c & S0 & D & Cap & Small & Low & ->)].
+ left;exact(Old ev rec tail C ev rec (or_introl eq_refl) b len (or_introl(Back b len Del))).
+ rewrite Slot in S0;injection S0 as <-.
destruct(Origin b c D Cap Small)as[(D0 & C0)|(Floor & Span & _ & [Size|Tiny])];[|right;lia|contradiction].
left;apply(Old ev rec tail C ev rec (or_introl eq_refl));right;exists l,c;auto 8.
Qed.

Lemma log_order_advance (en u:S) root stack ev rec tail l hp bs tx msg fence first owns:
current_chain en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
receipt_order en ->packet_segments en owns ->runtime_tables_owning en bs tx msg fence first owns ->
heap_ptr_at en hp ->observed_equal en u ev rec ->log_range_origin en u ev rec tail l hp ->
receipt_order u.
Proof.
intros C N (_ & (_ & Tl & _) & _ & L) Order Prefix
(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
Ptr Obs ((St & _ & _ & Slot) & Back & top & Top & Origin).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(receipt_order_advance en u ev rec tail root stack C N Tl Order (proj1 St) Obs _ _).
- intros Big q d A D Cap;rewrite Slot in A;injection A as <-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Origin d 1 D Cap Small)as[(D0 & C0)|(_ & _ & Size & _)];[exact(Big l d L D0 C0)|lia].
- intros b len [Del|(q & c & S0 & D & Cap & Small & Low & ->)].
+ exact(or_introl(or_introl(Back b len Del))).
+ rewrite Slot in S0;injection S0 as <-.
destruct(Origin b c D Cap Small)as[(D0 & C0)|(Floor & _)].
* left;right;exists l,c;auto 8.
* right;intros p r I a n W.
pose proof(Bounds a n (Prefix ev rec tail C p r (or_intror I) a n W))as B;lia.
Qed.

Theorem packet_log_dispatch (start en u:S) root stack ev rec tail l op bs tx msg fence first:
mapped start ->reached Qz15.entry_call start frame_dispatch_call en ->
160<=op<=164 ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
current_chain en ev rec tail ->reserved_chain en bs tx msg fence first((ev,rec)::tail) ->
placed_frame_buffer en ev ->guest_arenas en ->copy_ready en ->reserved_log en bs tx msg fence first ev ->
log_tail_apart en ev tail ->gas_cell en l 16<>panSem.Word(n2w 1) ->
receipt_packet_stack en msg ->packet_owner en bs tx msg fence first ->receipt_order en ->
evaluate(frame_dispatch_call,en)=(None,u) ->
xinv ev rec tail l u /\observed_equal en u ev rec /\receipt_packet_stack u msg /\packet_owner u bs tx msg fence first /\receipt_order u.
Proof.
intros M Site Range Fetch Men N X Chain C Buf Arena Ready Res Tail Big Floor (owns & Rt & Prefix) Order Call.
pose proof Rt as(hp & _ & _ & _ & Ptr & _ & Hi & _ & _ & _ & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_ & Pen & _ & L).
destruct(copy_cells en ev Buf Arena (Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
assert(Origin:log_range_origin en u ev rec tail l hp).
{ refine(log_dispatch_range start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
intros x more Eq Rtx Px.
assert(Top:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Eq;exact Ptr).
assert(Lx:gas_cell x ev 88=panSem.Word l)by(change(gas_cell(state_frame x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:log_tail_apart x ev tail)by(change(log_tail_apart(state_frame x)ev tail);rewrite Eq;exact Tail).
exact(reserved_frozen_log x ev rec tail l bs tx msg fence first hp more Px Lx
(reserved_log_transfer en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
pose proof(reserved_frozen_log en ev rec tail l bs tx msg fence first hp owns Pen L Res Tail Rt Ptr Hi)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)
as(_ & Bs & Ts & Keep & _ & stop & Top & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
destruct(log_meter_dispatch start en u root stack ev rec tail l op _ _ M Site Range Fetch Men N X Buf Arena
(load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as((_ & Obs) & _).
refine(conj(proj1 Origin)(conj Obs _));split.
- pose proof(log_packet_segments en u ev rec tail l hp stop root stack (above_message msg)
Chain N X Obs Top Origin Big Floor)as More.
intros e t rest K p r I b len Item.
destruct(More e t rest K p r I b len Item)as[Prev|Fresh];[exact Prev|lia].
- split;[|exact(log_order_advance en u root stack ev rec tail l hp bs tx msg fence first owns Chain N X Order Prefix Rt Ptr Obs Origin)].
exists(grown_regions owns hp stop);split.
+ apply(reserve_layout_growth en u bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Be).
intros old fresh warm B T W G a A;apply Keep;left;exists old,fresh,warm;auto.
+ exact(log_packet_segments en u ev rec tail l hp stop root stack owns Chain N X Obs Top Origin Big Prefix).
Qed.

Theorem packet_log_iteration (start x a u y:S) root stack ev rec tail l bs tx msg fence first (op:word 8):
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
xinv ev rec tail l a ->placed_frame_buffer x ev ->guest_arenas x ->copy_ready a ->
evaluate(frame_dispatch_call,a)=(None,u) ->
packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros M Site Hit Fetch Begin End Time Chain Nest Full Floor Own Order Xa Buf Arena Ready Call.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E,R.
exact(conj E(conj R(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(packet_owner_reserved start x bs tx msg fence first Full Floor Own)as(Res & Logs).
assert(R:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Begin;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Begin;exact Buf).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Begin;exact Arena).
pose proof(receipt_order_frame x a Begin Order)as Oa.
destruct(receipt_order_log a ev rec tail l Oa C Xa)as(Tail & Big).
destruct(packet_log_dispatch start a u root stack ev rec tail l (w2n op) bs tx msg fence first
M Site Range Fetch (path_mapped _ _ _ _ M Site) Nest Xa C R Ba Aa Ready
(reserved_log_transfer x a bs tx msg fence first ev Begin (Logs ev rec tail Chain ev rec (or_introl eq_refl)))
Tail Big (packet_stack_frame x a msg Begin Floor)(packet_owner_frame x a bs tx msg fence first Begin Own) Oa Call)
as(Xu & Obs & NewFloor & NewOwner & Ou).
split.
- refine(packet_unchanged_chain start x y ev rec tail l Full Chain Time _
(xinv_data u y root stack ev rec tail l Nest (f_equal(@memory_globals _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(state_frame y)p=memory(state_frame x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(packet_stack_frame u y msg End NewFloor)(conj(packet_owner_frame u y bs tx msg fence first End NewOwner)(receipt_order_frame u y End Ou))).
Qed.
End Qz30df.

Module Qz30e0.
Import Qz2ec3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21dd Qz2262 Qz13e7 Qz1b30 Qz36a Qz13b8 Qz1b17 Qz1c59 Qz1c5b Qza0 Qza1 Qz2ec4 Qz2eec Qz2ec5 Qz2ec2 Qzf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A writer can change the tables and the heap without moving any packet.
   Only scratch-resident headers are needed to identify the old segments. *)
Theorem packet_local_writer (start x a u y:S) root stack ev rec tail l bs tx msg fence first:
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
xinv ev rec tail l a ->xinv ev rec tail l u ->observed_equal a u ev rec ->
preserves_regions a u bs tx msg fence first ->
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Xu Obs Move Keep.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E,R.
exact(conj E(conj R(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
assert(Carry:forall Q:word 64->N->Prop,packet_segments a Q ->packet_segments u Q).
{ intros Q Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & _) & _).
pose proof Xa as(_ & (Act & Tl & _) & _).
refine(packet_survivor a u ev rec tail root stack Q C Nest Tl Old (proj1(proj1 Xu)) Obs _).
intros b len Item;exact(Old ev rec tail C ev rec (or_introl eq_refl) b len
(packet_headers_preserved a u ev rec Fe Act Keep b len Item)). }
split.
- refine(packet_unchanged_chain start x y ev rec tail l Full Chain Time _
(xinv_data u y root stack ev rec tail l Nest (f_equal(@memory_globals _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(state_frame y)p=memory(state_frame x)p);rewrite End,<-Begin;exact(Obs p L).
- split.
+ exact(packet_stack_frame u y msg End (Carry (above_message msg) (packet_stack_frame x a msg Begin Floor))).
+ split.
* exact(packet_owner_frame u y bs tx msg fence first End
(packet_owner_move a u bs tx msg fence first (packet_owner_frame x a bs tx msg fence first Begin Own) Move Carry)).
* refine(receipt_order_frame u y End _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & _) & _).
pose proof Xa as(_ & (Act & Tl & _) & _).
exact(receipt_order_advance a u ev rec tail root stack C Nest Tl (receipt_order_frame x a Begin Order)
(proj1(proj1 Xu)) Obs (ample_headers a u ev rec (proj1 C)(proj1(proj1(proj1 Xu))) Fe Act Keep)
(fun b len Item=>or_introl(packet_headers_preserved a u ev rec Fe Act Keep b len Item))).
Qed.
End Qz30e0.

Module Qz30e1.
Import Qz2ea4.
Import Qz45e.
Import Qz1ae5 Qza01 Qzd77.
Import Qz3072.
Import Qz30a1 Qz190f Qz18b3.
Import Qz30cd.
Import Qz30ce.
Import Qz30cf Qz1ba7 Qz1cb4.
Import Qz1a70.
Import Qz30a5 Qz30db.
Import Qz30a3 Qz1c59 Qz13eb.
Import Qz309f.
Import Qz30a2 Qz2ef.
Import Qz30dc Qz30dd Qzd9f Qz21d1.
Import Qz2ec3.
Import Qz12c.
Import Qz30df Qz20d3 Qz1e Qzaf.
Import Qz47f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2faa BBCopy Qz21dd Qz20e4 Qz20af Qz20b0 Qz1f6b Qz1f71 Qz13e7 Qz1b30 Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qz36a Qzfc5 Qzf58 Qz70 Qz2c4 Qz13b8 Qz1b17 Qz1c5b Qzeb Qz1928 Qz1d0 Qza0 Qz2ea5 Qz2eec Qz30e0 Qz2ec5 Qz2ec2 Qz1cb4 Qzf Qz15 Qz6f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A continuing iteration consumes at least the loop tick. This strict
   bound lets the caller establish its input facts from earlier steps. *)
Definition packet_writer_regions {F}(head:state 64 F) lower bs tx msg fence first (Live:state 64 F->Prop):=
forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->Live x ->live_history Live head x ->
forall a u(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->evaluate(frame_dispatch_call,a)=(None,u) ->
lower<=clock u ->preserves_regions a u bs tx msg fence first /\
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a).

(* These opcodes may change runtime tables but leave all packet headers
   in place. LOG, SELFDESTRUCT and calls also need the allocation case. *)
Import ListNotations.
Definition stationary_writer (v:N):=List.In v [49;59;60;63;71;84;85;93].

(* A covered handler only needs its own dispatch and the runtime
   information at the beginning of that iteration. *)
Definition packet_stationary_step {F}(start head:state 64 F) lower bs tx msg fence first (Live:state 64 F->Prop) (Covered:N->Prop):=
forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a u(op:word 8),state_frame a=state_frame x ->
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
preserves_regions a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a) ->
forall root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) ->
current_chain x ev rec tail ->reserved_full_head start x bs tx msg fence first ->
xinv ev rec tail l a ->placed_frame_buffer x ev ->
Covered(w2n op) ->xinv ev rec tail l u /\observed_equal a u ev rec /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p).

Definition receipt_packet_cases {F}(start head:state 64 F) lower bs tx msg fence first (Live:state 64 F->Prop) pl rows n bo arr log buf:=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
reserved_full_head start x bs tx msg fence first ->
(forall ev rec tail,current_chain x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
reserved_log x bs tx msg fence first p) ->
cleanup_step(dec_clock x)y j ->cleanup_exit_sites x y bs pl rows n bo arr tx log buf msg fence first.

Definition packet_store_step {F}(start head:state 64 F) lower bs tx msg fence first (Live Aux:state 64 F->Prop):=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->
reserved_full_head start x bs tx msg fence first ->
(forall ev rec tail,current_chain x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
reserved_log x bs tx msg fence first p) ->
Aux x ->
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
reached driver head frame_dispatch_call a ->lower<=clock u ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->
preserves_regions a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a) ->
forall root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) ->
current_chain x ev rec tail ->xinv ev rec tail l a ->placed_frame_buffer x ev ->
receipt_order x ->(w2n op=85 ->xinv ev rec tail l u /\observed_equal a u ev rec /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p)) /\
(w2n op=255 ->packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y)).

Lemma packet_switch_byte v:List.In v packet_writers ->~stationary_writer v ->
~List.In v log_bytes ->v<>255 ->List.In v launch_bytes.
Proof.
intros I Fixed Logs Last.
do 8 (destruct I as[Eq|I];[subst v;exfalso;apply Fixed;unfold stationary_writer;cbn;auto 10|]).
do 5 (destruct I as[Eq|I];[subst v;exfalso;apply Logs;cbn;auto 7|]).
do 6 (destruct I as[Eq|I];[subst v;cbn;auto 8|]).
destruct I as[Eq|[]];exact(False_rect _ (Last(eq_sym Eq))).
Qed.

Theorem packet_steps_from_cases (start head:S) lower bs tx msg fence first (Live Aux:S->Prop) Covered pl rows n bo arr log buf floor:
(forall x,Aux x ->payment_key_stack bs tx msg fence first x) ->
cleanup_packet_rule start head lower bs tx msg fence first ->
packet_launch_route start head lower ->packet_quiet_handler start head lower bs tx msg fence first Live ->
packet_paid_handler start head lower bs tx msg fence first Live Aux ->
packet_create_handler start head lower bs tx msg fence first Live Aux ->
packet_stationary_step start head lower bs tx msg fence first (fun x=>(Live x /\live_history Live head x) /\Aux x) Covered ->
packet_writer_regions head lower bs tx msg fence first Live ->
receipt_packet_cases start head lower bs tx msg fence first Live pl rows n bo arr log buf ->
creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->
Live x ->active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x) ->
(forall x,Live x ->caller_table_links x) ->
(forall x,Qzf58.driver_prefix head x ->mapped x) ->
(forall x,Qzf58.driver_prefix head x ->creation_journal_names x log) ->
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
(forall x,Qzf58.driver_prefix head x ->lower<=clock x ->guest_arenas x) ->
(forall v,stationary_writer v ->Covered v \/v=85) ->
packet_store_step start head lower bs tx msg fence first Live Aux ->
receipt_packet_steps start head lower bs tx msg fence first Live Aux.
Proof.
intros Keys Pop Launch Quiet Paid Create Solved Pass Cases Geo Addr Warm Links MapHead Jx M BaseStart SpongeStart Arena Class Store x y j Past On Run Next Lx H Ly Time W Evidence Bank Full Floor Own Order.
destruct(packet_owner_reserved start x bs tx msg fence first Full Floor Own)as(Res & Logs).
pose proof(Cases x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Order Res Logs)as Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
split;[intro Done;exact(Pop x y j Past On Run Next Time Bank Done Full Floor Own Order
(cleanup_from_exit start x y j bs pl rows n bo arr tx log buf msg fence first floor
M BaseStart SpongeStart (Jx x Past) (MapHead x Past) Bank Full Own Floor (Warm x Past On ltac:(lia) Lx) Addr (Links x Lx) Geo Run Next Done (Keys x Evidence) (Clean Done)))|].
intros pc u op a Pc Site Fetch Other Call End Here Bound NC EndFull No I.
destruct(Qz2df.frame_loop_enter x On)as(_ & _ & _ & Positive).
destruct(Pass x Past On ltac:(lia) Lx H a u op eq_refl Here Fetch No I Call Bound)as(Move & Copy).
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 Exec)as(E & Cur & _).
assert(C:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l & X) & _).
assert(Xa:xinv ev rec tail l a)by exact(xinv_data x a root stack ev rec tail l Nest eq_refl eq_refl X).
pose proof(Store x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Res Logs Evidence
pc u op Pc Site Fetch Other Call End Here Bound NC EndFull No I Move Copy root stack ev rec tail l Nest C Xa Buf Order)as(Write & Destruct).
destruct(classic(stationary_writer(w2n op)))as[Byte|OtherByte].
2:{ destruct(N.eq_dec (w2n op) 255)as[Hit|Other255];[exact(Destruct Hit)|].
destruct(classic(List.In(w2n op)log_bytes))as[IsLog|Skip].
2:{ pose proof(packet_switch_byte _ I OtherByte Skip Other255)as Byte.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Ca:current_chain a ev rec tail)by exact(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))).
assert(Handlers:launch_handler_sites (w2n op) frame_dispatch_call a a ev rec tail).
{
assert(Chain:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns & Rt & Ch).
exists owns;exact(conj(preserve_reservations_frame x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct((N.eqb (w2n op) 244 || N.eqb (w2n op) 250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind
(Arena x Past ltac:(lia)) ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb (w2n op) 241 || N.eqb (w2n op) 242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn [launch_bytes List.In] in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr
(Arena x Past ltac:(lia)) ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value
(Arena x Past ltac:(lia)) ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(owned_launch_fields (w2n op) frame_dispatch_call a a u ev rec tail l bs tx msg fence first
Ca Xa (packet_owner_frame x a bs tx msg fence first eq_refl Own) Byte (reached_root _ _) Fetch
(path_mapped _ _ _ _ M Site) Fr Gap Handlers Call)as(Sites & Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte
(Arena x Past ltac:(lia)) ev rec tail root stack C Exec Nest Buf)as(By & Route).
pose proof(publication_fresh start a u ev rec tail lower
(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ M Site)) Route)as Fresh.
pose proof(launch_packet_post start x a u y lower root stack ev rec tail l bs tx msg fence first
eq_refl End C Nest Xa Floor Own Order Move Route Cells Fresh)as Post.
split;[|exact Post].
rewrite EndFull in By,Post|-*.
exact(launch_packet_head start x u lower root stack ev rec tail pc bs tx msg fence first
(path_mapped _ _ _ _ M Site) (Arena x Past ltac:(lia)) Call C Nest Res Move Route By
(proj2(proj2 Post)) Cells Fresh Sites). }
exact(packet_log_iteration start x a u y root stack ev rec tail l bs tx msg fence first op
M Site IsLog Fetch eq_refl End ltac:(lia) C Nest Full Floor Own Order Xa Buf (Arena x Past ltac:(lia))
(Copy(or_intror IsLog)) Call). }
assert(Ready:xinv ev rec tail l u /\observed_equal a u ev rec /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p)).
{ destruct(Class _ Byte)as[Hit|Hit85].
2:{
exact(Write Hit85). }
exact(Solved x Past On ltac:(lia) (conj (conj Lx H) Evidence) a u op eq_refl Site Fetch Call Bound Move Copy root stack ev rec tail l Nest C Res Xa Buf Hit). }
destruct Ready as(Xu & Obs & Keep).
exact(packet_local_writer start x a u y root stack ev rec tail l bs tx msg fence first eq_refl End
ltac:(lia) C Nest Full Floor Own Order Xa Xu Obs Move Keep).
Qed.
End Qz30e1.

Module Qz30e2.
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
Import Qz1cd5 Qz2118 Qz1a70 Qzd77 Qz12c Qz1935 Qz207 Qz36a Qzd6c Qzf58 Qz70 Qz1934 Qz1c4a Qza0 Qza1 Qz3060 Qz2e75 Qz2e9f Qz30e1 Qz3062 Qz1ba7 Qz1b21 Qzd8d Qzd81 Qz819 Qza12 Qz1a0.
Import Qz2ea5.
Import Qz1f6e.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

Section StorageHead.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).

(* Observe both the deletion table and the heap-backed log vector.
   The existing consumers for deletion-only writes use the left injection. *)
Definition packet_observed (s:state 64 F) frames lo b len:=
(reserved_chain s bs tx msg fence first frames /\exists p r,List.In(p,r)frames /\packet_allocations s p b len) \/
(lo<w2n b+len /\exists ws item,live_cache s ws item /\instance_segments item b len).

Definition packet_cache_gap (s:state 64 F) (frames:list(word 64*word 64)):=
forall ws item,live_cache s ws item ->forall p r,List.In(p,r)frames ->
forall base len,packet_allocations s p base len ->
forall d size,instance_segments item d size ->w2n msg+176<=w2n d ->segment_apart base len d size.

Definition storage_head (s:state 64 F) frames :=
receipt_cache_owner s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
(forall ws item,live_cache s ws item ->forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
(reserved_chain s bs tx msg fence first frames ->packet_cache_gap s frames) /\
exists address lo prior,w2n tx<=lo /\
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\pointer_floor lo prior /\
registered_gap s prior (packet_observed s frames lo).

Lemma storage_head_eq x y frames:
state_frame y=state_frame x ->storage_head x frames ->storage_head y frames.
Proof.
intros E ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & State & Floor & Gap).
assert(Mem:memory y=memory x)by exact(f_equal (@memory _ _) E).
assert(Gl:globals y=globals x)by exact(f_equal (@globals _ _) E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal (@memaddrs _ _) E).
assert(B:be y=be x)by exact(f_equal (@be _ _) E).
assert(MG:memory_globals y=memory_globals x)by(unfold memory_globals;now rewrite Mem,Gl).
pose proof(fun w q H=>live_cache_same y x w q H (eq_sym MG)(eq_sym Dom)(eq_sym B))as Back.
pose proof(reserved_chain_mg y x bs tx msg fence first frames (eq_sym Mem)(eq_sym Gl)(eq_sym Dom)(eq_sym B))as R.
assert(Rel:forall p b len,packet_allocations y p b len ->packet_allocations x p b len).
{ unfold packet_allocations,relocated_segment,gas_cell;now rewrite Mem. }
split.
{ exists ws,item;refine(conj Gaps(conj(cache_placed_eq _ _ _ _ E Place)(conj(live_cache_same _ _ _ _ Cache MG Dom B)_))).
exact(preserve_reservations_frame x y bs tx msg fence first E _ Tables). }
split;[intros w q H;exact(Loc w q (Back w q H))|split].
{ intros C w q H p r I b len L;exact(High(R C) w q (Back w q H) p r I b len (Rel p b len L)). }
exists address,lo,prior;refine((conj Low(conj(rollback_live_p_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E State)(conj Floor _)))).
intros h q H Ready Reg b len c k Watch Seg.
assert(Hs:heap_ptr_at x h)by(unfold heap_ptr_at;rewrite <-(f_equal (@globals _ _) E:globals y=globals x);exact H).
assert(Rs:reusable_instance_ready x h q).
{ destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame y x h h _ _ _ (table_lanes q)_ Contents (N.le_refl _) Width eq_refl);
[symmetry;exact(f_equal (@memaddrs _ _)E)|symmetry;exact(f_equal (@be _ _)E)|intros;now rewrite Mem]. }
apply(Gap h q Hs Rs Reg b len c k);[|exact Seg].
destruct Watch as[(C & p & r & I & L)|(Above & w & it & K & S)].
- left;split;[exact(R C)|exists p,r;exact(conj I(Rel p b len L))].
- right;split;[exact Above|exists w,it;exact(conj(Back w it K)S)].
Qed.

Theorem storage_head_sites:
w2n log<=w2n tx ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
lower<=clock x ->Live x ->live_history Live head x ->forall ev rec tail,current_chain x ev rec tail ->storage_head x ((ev,rec)::tail)) ->
receipt_packet_cases start head lower bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros LogTx Heads;split.
- intros x y j Past On Run Next L H Ly Cut Work Bank Full Stack Owner Order (_ & R) Logs Clean
child rec parent prev rest Chain Fp Above Startup Obs P count N Positive.
assert(Time:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(Heads x Past On Time L H child rec _ Chain)as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
pose proof(R child rec _ Chain)as All.
refine(registered_parked x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor _ _).
+ refine(reserved_chain_sub _ _ _ _ _ _ _ _ All _);intros p I;now right.
+ intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]].
- intros x Past On Time L H Keys Targets a u byte E Visit Fetch Call Low ev rec tail Chain Route.
destruct(storage_head_eq x a _ E (Heads x Past On Time L H ev rec tail Chain))as(Owner & Loc & High & Write).
refine(access_registered a _ bs pl rows n bo arr tx log buf msg fence first byte Owner Loc _ _ _).
+ intros R w i C p r I b len Rel;exact(High R w i C p r I b len(or_introl Rel)).
+ intro Byte;destruct Route as[(_ & R)|(Wrong & _)];[exact R|lia].
+ intros _;destruct Write as(address & lo & prior & BelowPrior & State & Floor & Gap).
exists address,lo,prior;refine(conj (N.le_trans _ _ _ LogTx BelowPrior)(conj State(conj Floor _))).
intros hp q Hp Ready Reg b len c k Watch Seg;apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(Rsv & p & r & I & Rel)|Cache];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]].
Qed.
End StorageHead.
End Qz30e2.

Module Qz30e3.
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
Import alignment.
Import SourceSemantics.
Import extra.
Import Qz1cd5 Qzd77 Qz172c Qz1a9c Qzd6c Qzf0f Qz2e75 Qz3062 Qz30e2 Qz1ba7 Qz1b21 Qz81e Qzd81 Qz1a68 Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.

(* A single nonce entry takes 16 bytes. The cache setter preserves
   separation even for regions smaller than a memory frame packet. *)
Definition cache_separation_step (hp:word 64) item post :=
forall b len,88<=w2n b ->16<=len ->w2n b+len<=w2n hp ->
(forall c k,instance_segments item c k ->segment_apart b len c k) ->
forall c k,instance_segments post c k ->segment_apart b len c k.

Lemma inner_segment_span {F}(s:state 64 F)hp r c k:
reusable_instance_ready s hp r ->instance_segments r c k ->w2n(table_address r)<=w2n c /\24<=k /\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(ready_segments_below s hp r c k Row Seg)as B.
destruct Row as(Base & _ & Wide & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold instance_segments,array_segments,table_segment in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity,Qza12.table_stride in *;nia.
Qed.
End Qz30e3.

Module Qz30e4.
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
Import Qz1cd5 Qz20f7 Qz21cc Qzd77 Qz12c Qz172c Qz170b Qz1935 Qzd6c Qz281 Qz1ac2 Qzf0f Qz30e2 Qz1ba7 Qz1b21 Qzd8d Qzdff Qzd81 Qza12 Qzdfe.
Import Qz1f6e.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* An existing packet region is covered by the old reservation. A new
   allocation is above both the old cache and the registered rows. *)
Theorem storage_heap_step {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp stop:
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
table_heap_frame s t hp stop ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
(reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) \/
w2n hp<=w2n b) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next.
Proof.
intros ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
Frame Ws J L C Before After Step.
pose proof Frame as[Ptr Top Al (Mono & Max) Bs Ts Dom Byte Words].
pose proof Cache as(h & H & _ & _ & BaseWs & W).
pose proof(heap_fold s hp h Ptr H)as Same;subst h.
pose proof(cache_regions_fit s hp ws item BaseWs W)as Fit.
assert(Live:live_cache t ws item).
{ exists stop;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(cache_regions_frame s t hp stop ws item W Mono Ws Dom Byte).
intros b len a Seg (_ & End);apply Words;specialize(Fit b len Seg);lia. }
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(owning_heap_frame s t _ _ _ _ _ _ hp stop Tables Frame)))).
destruct Place as(l & u & Min & P).
pose proof P as(tab & b & k & v & c & S & Bound & _).
pose proof W as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit (table_address item) 88 (or_intror (or_introl (conj eq_refl eq_refl))))as(_ & _ & End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k (or_intror Seg));lia. }
exists address,lo,prior;split;[exact Low|split].
{ exact(rollback_live_p_heap s t hp stop bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first prior R Frame J L C Before After). }
split;[exact Fl|].
intros h r Ht Rt Registered b len c k Alloc Seg.
destruct R as(rn & rows0 & _ & _ & _ & _ & (p & old & fresh & warm & Lay) & _ & Ext & Cover).
pose proof(heap_fold s hp p Ptr(proj1 Lay))as E;subst p.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first rows0 q Ext I hp old fresh warm Lay)as(Rq & _).
pose proof Rq as(Base & Width & Wide & Contents).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide)as Bounds.
assert(Ready:reusable_instance_ready t stop q).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q)_ Contents Mono Width eq_refl Dom Byte).
intros d m a A (_ & End);apply Words;destruct(Bounds d m A)as(_ & _ & Bound);lia. }
assert(q=r)by exact(reusable_address_unique t stop h q r Ready Rt Eq);subst q.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+ exact(Apart hp r Ptr Rq Registered b len c k (or_introl Old) Seg).
+ right;destruct(Bounds c k Seg)as(_ & _ & Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End Qz30e4.

Module Qz30e5.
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
Import Qzeec Qz1cd1 Qz24ed Qz219b Qz1c04 Qz257 Qzd6c Qz281 Qz1bf1 Qzeeb Qz1d0 Qz30e2 Qz30e4 Qz1ba7 Qz15.
Import Qzf76 Qz22f3 Qz1d88 Qz20ae Qz207c Qz22f4 Qz22f5 Qz1c18 Qz1c10 Qz12c Qz13e7 Qz13e2 Qz1418 Qz13eb Qz1b30 Qz200 Qz96 Qz1b20 Qz36a Qzd9f Qz1e Qz13b8 Qzfa Qz1b17 Qz1928 Qz1c05 Qzf0e Qz2ec1 Qz2ec2 Qz13fd Qz1b21 Qzf Qz1fe9 Qz1925 Qz352 Qz363 Qz1a0 Qz1b1f Qz9b.
Import Qz1b27 Qz1b26 Qz1b1a Qz819 Qz1c07.
Import Qz1f6e.
Import Qz2ec4 Qz2ec3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

Local Opaque opcode_effect_check stack_effect.

(* Instantiate the packet theorem with membership in the original chain.
   This retains the provenance of the vector as well as the deletion table. *)
Definition chain_regions (s:S) (frames:list(word 64*word 64)) b len:=
exists p r,List.In(p,r)frames /\packet_allocations s p b len.

Lemma chain_regions_seed s ev rec tail:
current_chain s ev rec tail ->packet_segments s (chain_regions s ((ev,rec)::tail)).
Proof.
intros(E & R & Chain) e top rest (E' & R' & Other).
rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(chain_determined s ev rec _ Chain _ Other)as Eq;injection Eq as <-.
intros p r I b len Item;exists p,r;auto.
Qed.

Lemma chain_regions_exit (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
startup_stack t ev rec ->observed_equal s t ev rec ->
current_chain t ev rec tail.
Proof.
intros(_ & _ & Chain) N (E & R & _) Obs.
exact(conj E(conj R(transport_spill_links s t ev rec _ _ Chain
(proj1(nested_link_cells _ _ _ _ _ N)) Obs))).
Qed.

Theorem storage_priced input ctxt s0 k (a out:S) root stack ev rec tail (op:word 8) l bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call a ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
current_chain a ev rec tail ->receipt_order a ->
storage_head bs pl rows n bo arr tx log buf msg fence first a ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first out ((ev,rec)::tail).
Proof.
intros D start Site Price Fetch M N Live Call Before After R Chain Ord Old.
pose proof R as(_ & (hp & old & fresh & warm & Hp & Al & Hi & _) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(packet_priced input ctxt s0 k a out root stack ev rec tail op hp l _ D Site Price Fetch M N Live Hp Hi Chain Call
(conj(chain_regions_seed a ev rec tail Chain) Ord))as(Xu & Obs & Back & _).
pose proof(chain_regions_exit a out ev rec tail root stack Chain N (proj1(proj1 Xu)) Obs)as Cu.
destruct(priced_dispatch_footprint a out ev rec hp op Price Fetch M Fe Low Gap (proj1 Sx) Hp Hi Call)as(_ & K & W).
pose proof(priced_dispatch_counters a out ev rec op M Fe (proj1 Sx) Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(storage_heap_step a out bs pl rows n bo arr tx log buf msg fence first _ _ hp hp Old _ _
(J Qz281.journal_key ltac:(cbn;tauto)) (J (strlit "journal") ltac:(cbn;tauto)) (J (strlit "journal_cap") ltac:(cbn;tauto)) Before After _).
- constructor;[exact Hp|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Call).
- intros _ p r I b len Seg;left;exact(conj R(Back ev rec tail Cu p r I b len Seg)).
Qed.
End Qz30e5.

Module Qz30e6.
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
Import Qz1f0b Qz1cd5 Qz1cdf Qz21cc Qz21ad Qz265b Qz2172 Qzd77 Qz172c Qz1a9c Qz1f6e Qzd6c Qzf0f Qz2e75 Qz3062 Qz30e3 Qz30e2 Qz30e5 Qz1ba7 Qzf20 Qz819 Qza12.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Freeze packet locations at dispatch. Operand-stack writes need only
   preserve heap data until we reidentify the chain on return. *)
Definition store_bundle {F}(s:state 64 F) bs pl rows n bo arr tx log buf msg fence first ws kb (X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X /\
exists item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg item /\
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
(forall b len,X b len ->forall c k,instance_segments item c k ->segment_apart b len c k) /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner /\
(forall q,List.In q inner ->apart_from(fun b len=>X b len \/cache_regions ws item b len)q).

Theorem store_bundle_entry (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
reserved_chain s bs tx msg fence first frames ->w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames).
Proof.
intros builder ((w0 & i0 & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
(owns & Own & Full) Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
set(X:=fun b len=>(exists p r,List.In(p,r)frames /\packet_allocations s p b len) \/cache_regions ws item b len).
assert(Clear:forall q,List.In q inner ->apart_from X q).
{ intros q I.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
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
- refine(runtime_subset s bs tx msg fence first _ _ Own _).
intros b len (p & r & I & Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len (p & r & I & Rel) c k Seg.
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+ exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+ right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.

Theorem store_bundle_exit (t:S)bs pl rows n bo arr tx log buf msg fence first frames ws kb X:
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->X b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames.
Proof.
intros (RT & item & address & next & (Placed & Prefix) & Gaps & Loc & High & (nextP & (rn & Data) & Floor) & Saved) Back.
pose proof(proj1 Prefix)as Live.
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(cache_owns t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact Loc. }
split.
{ intros _ w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
intros c k Seg _;exact(High b len (Back p r I b len Rel) c k Seg). }
exists address,(w2n tx),nextP;split;[apply N.le_refl|split;[exists rn,next;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first next q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(reusable_address_unique t top h q r Q Ready Eq);subst q.
apply(Saved r I b len c k);[|exact Seg].
destruct Alloc as[(_ & p & v & Hit & Rel)|(Above & w & it & Now & Part)].
- left;exact(Back p v Hit b len Rel).
- destruct(live_cache_unique t ws item w it Live Now)as(-> & ->).
right;right;exact Part.
Qed.
End Qz30e6.

Module Qz30e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qz50d Qzb Qz190d Qzd7d Qz2d0 Qz176e Qz377 Qz1e Qz348 Qz2ef Qz1d0 Qza0 Qz2e76 Qz2e77 Qz190c Qz190e Qz18c0 Qz18ba Qz18d5 Qz1e3 Qzf20 Qz15 Qz18b3.
Open Scope N_scope.

Import alignment.
Definition sender_aligned {F}(x:state 64 F)msg(base:word 64->N->Prop):=
exists key,gas_cell x msg 16=Word key /\aligned 3 key /\base key 24.

Lemma sender_aligned_keep {F}(x y:state 64 F)msg base:
gas_cell y msg 16=gas_cell x msg 16 ->sender_aligned x msg base ->sender_aligned y msg base.
Proof. intros E (key & Cell & Al);exists key;now rewrite E. Qed.

Import Qz30e6.
Definition payment_bag {F}(s:state 64 F) bs pl rows n bo arr tx log buf msg fence first:=
exists world kb X,store_bundle s bs pl rows n bo arr tx log buf msg fence first world kb X.

Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition payment_creation_children msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
((child=function_body guestFn_account_deployable /\seed en packet stop) \/ (child=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached Qz15.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->registered mid ->caller_table_links en ->sender_aligned en msg base ->
payment_bag en bs pl rows n bo arr tx log buf msg fence first ->
caller_table_links mid /\(child=function_body guestFn_account_deployable ->sender_aligned mid msg base /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first).

Theorem payment_creation_route msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,state_frame t=state_frame s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->empty_word start ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
payment_creation_children msg tx log buf dir floor fence first base watch seed bridge ->
creation_child_layouts_between start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz15.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,Qz1d0.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route)) packet stop) ->
sender_aligned route msg base ->payment_bag route bs pl rows n bo arr tx log buf msg fence first ->
(forall a b:state 64 F,state_frame b=state_frame a ->payment_bag a bs pl rows n bo arr tx log buf msg fence first ->payment_bag b bs pl rows n bo arr tx log buf msg fence first) ->registered route ->registered last /\(caller_table_links route ->caller_table_links last) /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Links Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Align Bag0 BagFrame Init.
set(P:=fun s:state 64 F=>registered s /\(caller_table_links route ->caller_table_links s) /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (T & L & W);split;[exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
split;[intro X;exact(caller_table_links_frame u v E (L X))|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|split;[auto|reflexivity]]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached Qz15.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=function_body guestFn_account_deployable /\seed en packet stop) \/(p=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->
(caller_table_links route ->sender_aligned en msg base /\payment_bag en bs pl rows n bo arr tx log buf msg fence first) ->
(p=function_body guestFn_account_deployable ->bridge mid packet stop /\(caller_table_links route ->sender_aligned mid msg base /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first)) /\P mid).
{ intros p en mid v Kind To Ev T (Reg & L & W) Al.
assert(ChildOrigin:wrapper_packet_origin start lower p en msg packet).
{ destruct Origin as(site & ls & ret & V & E & R & C & N & Hp & Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ At To)))))))). }
destruct(Calls en mid p v packet stop Kind
ChildOrigin
(reached_trans _ _ _ _ _ _ Outer To) Ev T Room Span Before Reg)as(Next & R & K).
pose proof(fun X=>Links en mid p v packet stop Kind ChildOrigin
(reached_trans _ _ _ _ _ _ Outer To) Ev T Room Span Before Reg R (L X) (proj1(Al X))(proj2(Al X)))as Pair.
split;[intro E;split;[exact(Next E)|intro X;exact(proj2(Pair X) E)]|].
split;[exact R|split;[intro X;exact(proj1(Pair X))|]].
intros a A;exact(eq_trans(K a A)(W a A)). }
change(P last).
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out (fun s=>bridge s packet stop /\(caller_table_links route ->sender_aligned s msg base /\payment_bag s bs pl rows n bo arr tx log buf msg fence first)) mid r
(fun u v E H=>conj(FrameBridge u v packet stop E (proj1 H))
(fun X=>conj(sender_aligned_keep u v msg base (f_equal(fun z=>gas_cell z msg 16)E) (proj1(proj2 H X)))(BagFrame u v E (proj2(proj2 H X))))) Ev Good I _ _ _).
+ intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v (or_introl(conj eq_refl (Seed ls rt Enter))) To Ex ltac:(lia) Live (fun _=>conj Align (BagFrame route en eq_refl Bag0)))as(Next & Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(global_word_after _ en z _ (strlit "evm_empty")
(reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ Outer To) Empty) Ex).
+ intros en z v To Ex T Name (Next & Al) Live;exact(proj2(Use _ en z v (or_intror(conj eq_refl(conj(Name msg Msg)Next))) To Ex ltac:(lia) Live Al)).
+ intros en z v To Output E Ex ((Tables & Catalog) & L & W).
destruct(collision_keeps_registered_packet en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output E Room Tables Catalog Ex)
as(T & C & K);split;[exact(conj T C)|split].
* intro X;exact(payment_collision_links en z packet v bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output E Room Tables Ex (L X)).
* intros a A;exact(eq_trans(K a(Before a A))(W a A)).
- intros post To Ex Output ((Tables & Catalog) & L & W).
destruct(wrapper_results_keep_registered_packet post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl)) ltac:(lia)
(path_mapped _ _ _ _ Mr To) Output Room Tables Catalog Ex)as(T & C & K).
split;[exact(conj T C)|split].
* intro X;exact(payment_result_links post last packet _ bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output Room Tables Ex (L X)).
* intros a A;exact(eq_trans(K a(Before a A))(W a A)).
Qed.

End Creation.
End Qz30e7.

Module Qz30e8.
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
Import Qzd80 Qz1cde Qz1f0b Qz1cd5 Qz1f5c Qz265b Qzd77 Qz12c Qz190f Qzd6c Qz2e75 Qz2e71 Qz30e7 Qzd8c Qzf20 Qz819 Qza12 Qza01 Qz18c4.
Open Scope N_scope.

Definition creation_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
exists ws item,
cache_record_gaps bs tx msg item /\cache_placed s ws bs /\live_cache s ws item /\
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).

Lemma cold_payment_bag {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first (owns:word 64->N->Prop):
message_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->storage_before s tx fence ->owner_journal s tx log ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Tables Sub Base Key Bound Names Cold Journal (ws & item & Loc & Placed & Cache & Gap & Group).
assert(Active:active_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Tables as(h & o & f & w & Ptr & A & Cap & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & (Ready & Pair) & ND & Bounds).
exists h,o,f,w;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact ND|intros b k R;exact(Bounds b k(Sub b k R))]].
intros r I;destruct(Ready r I)as(R & Ap);split;[exact R|].
intros b len c k B C;exact(Ap b len c k(Sub b len B)C). }
destruct(cold_storage_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Base Bound Names Cold Journal)
as(address & Rows).
pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Room & _).
assert(Apart:cache_key_apart ws item bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Loc b len Seg)as([Low|High] & _);lia. }
(* The key parameter reserves 32 bytes. The entire block key workspace
    is already separate, including after cache relocation. *)
exists ws,(block_key_address bs),(fun _ _=>False);split.
- exact(runtime_subset s bs tx msg fence first _ _ Group (fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _ (conj Rows _))))).
+ refine(cache_owned_return s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold segment_apart in *;lia.
+ intros b len Bad;contradiction.
+ intros q Bad;contradiction.
Qed.
End Qz30e8.

Module Qz30e9.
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
Import Qzd80 Qzc42 Qzd77 Qzd79 Qz174d Qzd78 Qzd8c Qzf20 Qza12 Qz145a Qz1869.
Open Scope N_scope.

(* The witness cache may have grown in earlier transactions. Only its
   upper endpoint matters for separation from the new warm tables. *)
Lemma message_reserve_extra {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns extra pl0 rows0 n0 bo0 arr0 buf0:
ordinary_mark_layout bs pl0 rows0 n0 bo0 arr0 tx log buf0 extra s ->
(forall b len,extra b len ->w2n b+len<=w2n msg) ->
message_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
warmed_message_tables s msg fence first ->
runtime_tables_owning s bs tx msg fence first (fun b len=>
message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len).
Proof.
intros ((hp0 & o & f & H0 & _ & _ & _ & _ & _ & _ & B0 & T0 & _ & Old & _) & Ext & Apart) End (hp & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & Bs & Ts &
Bl & Tx & W & Group & ND & Bounds) Sub (h & wm & _ & _ & _ & _ & _ & _ & B & G & _ & Floor).
assert(Eq:warm=wm).
{ refine(bound_instance_list_unique s hp h msg _ warm wm W B _ _).
- intros r I;exact(proj1(proj1 Group r (in_or_app _ _ _ (or_intror I)))).
- intros r I;exact(proj1(proj1 G r I)). }
subst wm.
(* Bound table slots identify the same instances even when the
    caller uses different payload and builder reservations. *)
assert(EO:old=o).
{ refine(bound_instance_list_unique s hp hp0 bs _ old o Bl B0 _ _).
- intros r I;exact(proj1(proj1 Group r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- intros r I;exact(proj1(proj1 Old r (in_or_app _ _ _ (or_introl I)))). }
assert(EF:fresh=f).
{ refine(bound_instance_list_unique s hp hp0 tx _ fresh f Tx T0 _ _).
- intros r I;exact(proj1(proj1 Group r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- intros r I;exact(proj1(proj1 Old r (in_or_app _ _ _ (or_intror I)))). }
subst o f.
apply seed_owned_runtime_tables.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(Ready & Away).
split;[exact Ready|].
intros b len c k [R|X] Seg;[exact(Away b len c k(Sub b len R)Seg)|].
apply in_app_or in I as[L|R];[exact(Apart hp0 old fresh H0 B0 T0 Old r L b len c k X Seg)|].
specialize(Floor r R);specialize(End b len X).
pose proof(proj1(instance_span s hp r c k Ready Seg));left;lia.
- intros b len [I|X];[exact(Bounds b len(Sub b len I))|exact(Ext hp H b len X)].
Qed.
End Qz30e9.

Module Qz30ea.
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
Import Qzd80 Qzdfc Qz1cd5 Qz1f5c Qz2645 Qz2e3 Qzd77 Qz15cb Qz17f3 Qz257 Qz5f6 Qz180c Qz45e Qz24e Qzd6c Qz2791 Qz1d1 Qz1e Qz957 Qz174d Qz1813 Qz150a Qz157b Qz1dd Qz1d0 Qz2e73 Qz30e8 Qz30e9 Qzd8c Qz1db Qzf Qz819 Qza12 Qz15 Qz1837 Qza01 Qz1a0 Qz1869 Qzc46.
Open Scope N_scope.
Local Definition warm_cut:=before_mark process_message_binding environment_allocation.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qz957.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma warm_world_check:
List.forallb(Qz257.entry_ok (strlit "ws") warm_member)(functions guestAst)=true /\
keeps_key (strlit "ws") warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Lemma warm_world_count {F}(e site:state 64 F):
code e=guest_table ->caller_path process_message_binding invoke_message site environment_allocation e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(run_keeps_key _ _ (proj1 warm_world_check)(warm_cut,e) C (proj2 warm_world_check) _ t Run).
Qed.

Definition admission_cache {F}(e:state 64 F)bs pl rows n bo arr tx log buf:=
exists world item,w2n sponge_frontier<=w2n world /\witness_storage_cache e tx world item /\
cache_placed e world bs /\
(forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\segment_apart log journal_bytes c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)e.

Lemma admission_cache_ready {F}(start site e:state 64 F)lower bs pl rows n bo arr tx log buf msg fence first owns pl0 rows0 n0 bo0 arr0 buf0:
mapped start ->admission_route start site e lower ->w2n sponge_frontier<=w2n bs ->
message_tables_owning site bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
warmed_message_tables site msg fence first ->
admission_cache e bs pl0 rows0 n0 bo0 arr0 tx log buf0 ->
creation_cache site bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M (pre & mid & Root & Fresh & ToE & Path & Time & Heap & Fr & Keep) Base Tables Sub Warm
(world & item & Low & Cache & Place & Gap & Layout).
assert(R:reached Qz15.entry_call start(transaction_after_fresh false)mid).
{ rewrite tx_body_split in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
pose proof(path_code _ _ (path_code _ _ (proj1 M) _ _ R) _ _ (cut_path_reaches _ _ _ _ _ ToE))as Code.
assert(First:first_before environment_mark process_message_binding(transaction_after_fresh false)=Some environment_allocation)
by(vm_compute;reflexivity).
destruct(split_caller_path environment_mark process_message_binding _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Head ToE)as ->.
destruct Fr as((h & t & H & T & Growth) & _ & Dom & Byte & Globals).
pose proof Tables as(top & _ & _ & _ & Ptr & Al & Cap & _ & TF & FM & _ & _ & _ & Ts & _).
unfold heap_ptr_at in T;rewrite Ptr in T;injection T as <-.
pose proof(Globals (strlit "ts")(or_introl eq_refl))as Gt.
specialize(Heap tx ltac:(now rewrite <-Gt) h H).
assert(Before:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low).
pose proof(cache_regions_fit e tx world item Before Cache)as Fit.
specialize Keep with (h:=h).
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a).
{ intros a L U;exact(Keep a H ltac:(lia) U). }
exists world,item;split;[|split;[|split;[|split]]].
- intros c k S;pose proof(Fit c k(or_intror S))as(_ & _ & B).
split;[exact(proj1(Gap c k S))|split;right;lia].
- apply(placed_cache_frame e site tx world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- exists top;refine(conj Ptr(conj Al(conj Cap(conj Before _)))).
refine(cache_regions_frame e site tx top world item Cache ltac:(lia) (warm_world_count e site Code Tail) Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_ & _ & B).
apply(Keep a H);unfold contained_word in Cell;[|lia].
destruct Seg as[(-> & _)|S];[lia|].
destruct Cache as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ S);lia.
- intros c k S;exact(proj1(proj2(Gap c k S))).
- refine(message_reserve_extra site bs pl rows n bo arr tx log buf msg fence first owns(cache_regions world item) pl0 rows0 n0 bo0 arr0 buf0
_ _ Tables Sub Warm).
+ refine(ordinary_mark_layout_older e site bs pl0 rows0 n0 bo0 arr0 tx log buf0 _ h top Layout _ H Ptr (proj1 Growth) Dom Byte Old).
exact(active_table_frame e site bs pl0 rows0 n0 bo0 arr0 tx log _ h top (proj1 Layout) H Ptr Al Growth
(Globals _ (or_intror(or_introl eq_refl))) Gt Dom Byte Old).
+ intros b len S;pose proof(Fit b len S)as(_ & _ & B);lia.
Qed.
End Qz30ea.

Module Qz30eb.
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
Import SourceSemantics.
Import Qz1cd5 Qz1f5c Qz12c Qz45e Qzd6c Qz174d Qzd78 Qz30ea Qz819 Qza12 Qza01 Qz1a0 Qzc46.
Open Scope N_scope.

(* The ordinary sender traversal only accepts reservations at or above bs.
   The old prefix is already protected by every active table group. *)
Lemma reserve_high_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item regions:
w2n sponge_frontier<=w2n world ->witness_storage_cache s tx world item ->
cache_placed s world bs ->
(forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\segment_apart log journal_bytes c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
(forall c k,instance_segments item c k ->w2n(block_key_address bs)+64<=w2n c ->regions c k) ->
admission_cache s bs pl rows n bo arr tx log buf.
Proof.
intros Low Cache Placed Gap (Active & _ & Apart) High.
exists world,item;refine(conj Low(conj Cache(conj Placed(conj Gap(conj Active _))))).
pose proof(cache_regions_fit s tx world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
split.
- intros h H b len Region;destruct(Fit _ _ Region)as(L & Size & End).
destruct Active as(top & _ & _ & Ptr & _ & _ & _ & Bound & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia.
- intros h old fresh H Bl Tx Group r I b len c k Region Sg.
destruct(Fit _ _ Region)as(L & _).
assert(Below:w2n b+len<=w2n bs \/regions b len).
{ destruct Region as[(-> & ->)|Seg].
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->;left;lia.
- destruct(proj1(Gap _ _ Seg))as[Early|Late];[now left|right;exact(High _ _ Seg Late)]. }
destruct Below as[Early|Late];[|exact(Apart h old fresh H Bl Tx Group r I b len c k Late Sg)].
destruct(proj1 Group r I)as(_ & Away).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)c k).
{ apply Away;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
Qed.
End Qz30eb.

Module Qz30ec.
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
Import SourceSemantics.
Import Qz1cd5 Qz1f5c Qz12c Qz45e Qzd6c Qz174d Qzd78 Qz30ea Qz819 Qza12 Qza01 Qz1a0 Qzc46.
Import Qz30eb Qz20f7 Qz150a.
Open Scope N_scope.

(* One compact interval covers the immutable witness forest. The arrays
   of a grown cache can be later than bs and need individual protection. *)
Definition admission_regions (bs world:word 64) item (base:word 64->N->Prop) b len:=
base b len \/ (b=world /\len=w2n bs-w2n world) \/
(instance_segments item b len /\w2n(block_key_address bs)+64<=w2n b).

Lemma admission_region_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item base:
witness_storage_cache s tx world item ->cache_placed s world bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(admission_regions bs world item base)s.
Proof.
intros (_ & (_ & Slot) & _ & Room & _) (_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _)
(_ & Ext & Apart) (Active & Size & Sep).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split;[exact Active|split].
- intros h H b len [B|[(-> & ->)|(Seg & _)]];[exact(Size h H b len B)| |exact(Ext h H b len(or_intror Seg))].
destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min & _).
destruct Active as(top & _ & _ & Ptr & _ & _ & Start & End & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia.
- intros h old fresh H Bl Tx Group r I b len c k [B|[(-> & ->)|(Seg & _)]] Sg.
+ exact(Sep h old fresh H Bl Tx Group r I b len c k B Sg).
+ destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min & _).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)c k).
{ apply(proj2(proj1 Group r I));[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
+ exact(Apart h old fresh H Bl Tx Group r I b len c k(or_intror Seg)Sg).
Qed.

Lemma admission_region_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf world item base:
w2n sponge_frontier<=w2n world ->w2n bs<=w2n log ->
witness_storage_cache s tx world item ->cache_placed s world bs ->
(forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\segment_apart log journal_bytes c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(admission_regions bs world item base)t ->
(forall b len a,admission_regions bs world item base b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a) ->
admission_cache t bs pl rows n bo arr tx log buf.
Proof.
intros Low Log Cache Placed Gap Name Dom Byte Layout Keep.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a L U;apply(Keep world (w2n bs-w2n world)a);[right;left;auto|unfold contained_word;lia|lia]. }
refine(reserve_high_cache t bs pl rows n bo arr tx log buf world item _ Low _ _ Gap Layout _).
- refine(cache_regions_frame s t tx tx world item Cache (N.le_refl _) Name Dom Byte _).
intros b len a [(-> & ->)|Seg] Cell.
+ apply Older;unfold contained_word in Cell;lia.
+ destruct(Gap b len Seg)as([Early|Late] & Sep & _).
* pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
apply Older;unfold contained_word in Cell;lia.
* apply(Keep b len a);[right;right;auto|exact Cell|unfold segment_apart in Sep;unfold contained_word in Cell;lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L U;apply Older;lia.
- intros;right;right;auto.
Qed.
End Qz30ec.

Module Qz30ed.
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
Import Qz1cd5 Qz2645 Qz2be Qz1564 Qzd Qz257 Qzb Qz180c Qz45e Qz8a6 Qz1e Qz9f8 Qz957 Qz174d Qz1884 Qz1883 Qz18e9 Qz1578 Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qza1 Qz30ea Qz30ec Qz1e3 Qzf Qz15 Qza01.
Open Scope N_scope.
Definition located_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf:=
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->witness_cache_after_workspaces start world) /\
admission_cache s bs pl rows n bo arr tx log buf.

Lemma located_cache_data {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf c dir floor:
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros M Data Dom Byte Scan (Work & world & item & Low & Cache & Place & Gap & Lc).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
split;[now rewrite Gl|].
exists world,item;refine(conj Low(conj _(conj _(conj Gap _)))).
- refine(cache_regions_frame s t tx tx world item Cache (N.le_refl _) _ Dom Byte _).
+ now rewrite Gl.
+ intros;now rewrite Mem.
- apply(placed_cache_frame s t tx world bs item Cache Place);intros;now rewrite Mem.
- exact(proj1(ordinary_lookup_data s t bs pl rows n bo arr tx log buf _ c dir floor M Data Dom Byte Lc Scan)).
Qed.

Local Definition read_cut:=function_body guestFn_get_account.
Local Definition read_calls:=Eval vm_compute in fwd_iter 22(Qz957.callees read_cut).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Lemma read_world_check:
List.forallb(Qz257.entry_ok (strlit "ws") read_member)(functions guestAst)=true /\
keeps_key (strlit "ws") read_member read_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Theorem account_located_cache input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key nib value (base:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out read_cut s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n log ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
(forall b len,base b len ->w2n bs<=w2n b) ->
query_owned base key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
evaluate(read_cut,s)=(Some(panSem.Return value),t) ->lower<=clock t ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Out Here Nib NB SB Floor Log Cell Buf Code High Q Name Layout Scan Run Time
(Work & world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & _ & w & K & Bound).
pose proof Nib as AtNib.
rewrite(output_descendant_nibble_origin input ctxt s0 k out s _ D Out Here)in Nib.
change(FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as <-.
set(regions:=admission_regions bs world item base).
assert(Cover:forall b len,regions b len ->w2n w+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ pose proof Cache as(_ & _ & _ & Room & Ready).
intros b len [B|[(-> & _)|(Seg & _)]];[specialize(High b len B);lia|lia|].
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
pose proof(reached_trans _ _ _ _ _ _ Out Here)as At.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ At)as Cs.
pose proof(run_keeps_key _ _ (proj1 read_world_check)(read_cut,s) Cs (proj2 read_world_check) _ t Run)as Gl.
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor regions w key value
D At AtNib NB SB ltac:(lia) ltac:(lia) Cover Cell Buf Code U P
(admission_region_layout s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
Scan Query Name Run Time)as(Lt & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[rewrite Gl;exact Work|].
exact(admission_region_cache s t bs pl rows n bo arr tx log buf world item base Low Log Cache Place Gap Gl Dom Byte Lt
(fun b len a R W _=>Keep b len a R W)).
Qed.
End Qz30ed.

Module Qz30ee.
Import Qz1f5c Qz45e Qzd44.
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
Import Qz2e5a Qz2dec Qz17f3 Qzb4d Qz45f Qz5f6 Qz186a Qz2d24 Qz26 Qz30c Qz1d1 Qz1e Qz1890 Qz2d25 Qz188c Qz2ef Qz7ca Qz157b Qz9ab Qz1d0 Qz1e3 Qzf Qz15 Qz1837 Qz7d2 Qz1a0 Qz1e2 Qz209 Qz102e Qz18b3.
Import Qz2e6f Qz30ed Qz30ea Qz1cd5 Qz20f7 Qzc46 Qz150a Qz130e Qzd6c Qza1 Qzd7f Qzd77 Qza01 Qz12c Qz1830 Qz174d Qz819 Qza12 Qze0d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,witness_cache_after_workspaces start world /\
witness_storage_cache m tx world item /\cache_placed m world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)m) ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->
lower<=clock p ->caller_table_links p ->
forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Index Source Head Tail Time Live tx' log' buf' J' B' Group'.
destruct(Source tx' log' buf' J' B' Group')
as(world & item & Work & Cache & Place & GapC & Layout).
destruct Index as(Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap).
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

rewrite J' in Journal;injection Journal as <-;rewrite B' in Name;injection Name as <-.
pose proof Group' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T' & _).
pose proof Group as(h & _ & _ & H & _ & _ & _ & TxFit & _ & T & _).
rewrite T' in T;injection T as <-.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & hcat & tabcat & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).

destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At ltac:(lia) Head)as(alloc & key & ToAlloc & Hp & Sender & Transfer).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx' log' buf' c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G & C & Words & Move).

pose proof Work as(Sponge & _ & (digits & HpD & Dig) & _).
assert(Digits:digit_workspace_before start world).
{ intros w Hw;unfold heap_ptr_at in HpD,Hw;rewrite HpD in Hw;injection Hw as <-;exact Dig. }
destruct(recovery_cache_words input ctxt s0 k pre m p lower world D U P Root Fresh Time Head Sponge Digits)
as(Gl & Keep).
specialize(Keep alloc key ToAlloc Hp).
pose proof G as(h0 & _ & _ & H0 & _ & _ & _ & TxKey & _).
unfold heap_ptr_at in H0;rewrite Hp in H0;injection H0 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_domain _ _ _ _ A)as Dom.
pose proof(reached_byte_order _ _ _ _ A)as Byte.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx' ->
(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory p a=memory m a).
{ intros a L U0 Away;rewrite Keep by lia;exact(Words h a H Away ltac:(lia)). }
pose proof Cache as(Bind & (_ & Slot) & _ & Room & Ready).
pose proof Place as(loCache & hiCache & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- intros w W;rewrite Gl,Bind in W;injection W as <-;exact Work.
- exists world,item;split;[exact Sponge|split;[|split;[|split]]].
+ refine(cache_regions_frame m p tx' tx' world item Cache (N.le_refl _) Gl Dom Byte _).
pose proof(cache_regions_fit m tx' world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Sponge) Cache)as Fit.
intros b len x S W;pose proof(Fit b len S)as(_ & _ & Top).
destruct S as[(-> & ->)|Seg];unfold contained_word in W.
* apply Older;lia.
* pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
pose proof(proj1(proj2(proj2(GapC b len Seg))));apply Older;lia.
+ exists loCache,hiCache;split;[exact Min|].
apply(cache_bounded_frame m p world bs loCache hiCache (table_address item) Forest Eq Room).
intros x L U0;apply Older;lia.
+ intros b len Seg;destruct(GapC b len Seg)as(L & J & _ & Sides);exact(conj L(conj J Sides)).
+ destruct(Transfer bs pl rows n bo arr tx' log' buf' c dir floor _ ltac:(lia) ltac:(lia)
(Move _ Layout) C)as(_ & _ & (Active & Size & Apart) & _).
split;[exact Active|split].
* intros top Ptr0 b len R;exact(Size top Ptr0 b len(or_introl R)).
* intros top old fresh Htop Bl Tr Gr q I b len x k0 R;exact(Apart top old fresh Htop Bl Tr Gr q I b len x k0(or_introl R)).
Qed.
End Qz30ee.

Module Qz30ef.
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
Import Qz2dec Qz1cd5 Qz1f5c Qz2645 Qz84d Qz17f3 Qz257 Qz45f Qz180c Qz45e Qzd7e Qzd79 Qz26 Qz30c Qzd6c Qz1e Qz957 Qzc45 Qz7ca Qz1dd Qz9ab Qz1d0 Qz130e Qz30ee Qzf Qz819 Qza12 Qz15 Qza01 Qz9ca Qzd14 Qz1a0 Qz89e Qz145a Qz9b Qzc46.
Open Scope N_scope.

Local Definition fresh_calls:=Eval vm_compute in fwd_iter 12(Qz957.callees Qz9ab.fresh_tx_call).
Local Definition fresh_member f:=List.existsb(fun g=>bool_decide(f=g))fresh_calls.
Lemma fresh_world_check:
List.forallb(Qz257.entry_ok (strlit "ws") fresh_member)(functions guestAst)=true /\
keeps_key (strlit "ws") fresh_member Qz9ab.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Definition prior_cache (start pre:state 64 HostMemory.HostMemory) (bs bo arr log:word 64) :=
exists hp world item old,heap_ptr_at pre hp /\witness_cache_after_workspaces start world /\
witness_storage_cache pre hp world item /\cache_placed pre world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
List.Forall2(represents_block_row pre bs)(block_rows++[account_index_table])old /\
instance_group pre hp(cache_regions world item)old.




Import Qz174d Qzd77 Qzd7f.
Lemma prior_cache_allocate (start pre m:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call pre ->
lower<=clock pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
prior_cache start pre bs bo arr log ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,witness_cache_after_workspaces start world /\
witness_storage_cache m tx world item /\cache_placed m world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)m.

Proof.
intros M Base U P At Time Fresh Seed Active.
destruct Seed
as(hp & world & item & old & H & Work & Cache & Place & Gap & Bl & Group).
destruct(fresh_call_block_frame start pre m lower M Base At U P Time Fresh)as(tx0 & Ptr & T & (_ & Dom & Byte & Words)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Active as(_ & _ & _ & _ & _ & _ & Bt & _ & _ & T0 & _).
rewrite T in T0;injection T0 as <-.
destruct(fresh_record_geometry start pre m M Base At Fresh)as(addr & stop & Lo & Next & T1 & Q & Al & Span & Tables).
rewrite T in T1;injection T1 as <-.
pose proof Work as(Low & _).
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low).
pose proof(cache_regions_fit pre hp world item Min Cache)as Fit.
pose proof(run_keeps_key _ _ (proj1 fresh_world_check)(Qz9ab.fresh_tx_call,pre)
(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_world_check) _ m Fresh)as Gl.
exists world,item;split;[exact Work|split;[|split;[|split;[exact Gap|]]]].
- refine(cache_regions_frame pre m hp hp world item Cache (N.le_refl _) Gl Dom Byte _).
intros b len x S W;destruct(Fit _ _ S)as(L & _ & Top);unfold contained_word in W;apply Words;lia.
- apply(placed_cache_frame pre m hp world bs item Cache Place);intros;apply Words;unfold sourceBase in Min;lia.
- split;[exact Active|split].
+ intros h Hh b len R;destruct(Fit _ _ R)as(L & Size & Top).
unfold heap_ptr_at in Hh;rewrite Q in Hh;injection Hh as <-;lia.
+ intros h os fs Hh O F0 Gr.
assert(B0:88<=w2n bs).
{ destruct Active as(top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exact(proj1(Bounds bs 80 (or_introl(or_introl(conj eq_refl eq_refl))))). }
pose proof(block_bindings_older pre m bs hp old B0 Bt Dom Words Bl)as Bm.
pose proof(Fit world 40(or_introl(conj eq_refl eq_refl)))as(_ & _ & Wtop).
destruct(record_instances m hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
pose proof(extend_by_transaction pre m hp stop _ old fresh Group
(fun b len R=>proj2(proj2(Fit b len R)))ltac:(lia) ltac:(lia) Dom Byte Words Layout)as All.
assert(Eo:os=old).
{ refine(bound_instance_list_unique m h stop bs _ os old O Bm _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _ (or_introl I)))). }
assert(Ef:fs=fresh).
{ refine(bound_instance_list_unique m h stop hp _ fs fresh F0 Slots _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _ (or_intror I)))). }
subst os fs;intros r I b len x k0 R;exact(proj2(proj1 All r I)b len x k0(or_introl R)).
Qed.
End Qz30ef.

Module Qz30f0.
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
Import Qz2dec Qz1cd5 Qz1f5c Qz84d Qz17f3 Qz12c Qz1448 Qz45f Qz45e Qz26 Qz30c Qz1e Qz10d5 Qzc45 Qz1493 Qz7ca Qzd78 Qz130e Qz30ef Qzf Qz819 Qza12 Qz15 Qz1a0 Qz2e61 Qzc46.
Import Qz1866.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* Only relocated cache segments require an extra reservation. *)
Definition entry_cache (start pre:state 64 HostMemory.HostMemory) (bs arr:word 64):=
exists hp world item,heap_ptr_at pre hp /\witness_cache_after_workspaces start world /\
witness_storage_cache pre hp world item /\cache_placed pre world bs /\
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b /\
represented_rows pre bs (fun old=>forall r,List.In r old ->
forall c k,instance_segments r c k ->segment_apart b len c k)).

Definition admission_entry_cache (start e:state 64 HostMemory.HostMemory) lower:=
forall pre m first bs pl rows n bo arr ws cells,
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
entry_cache start pre bs arr.

Import Qzd Qz2be Qz150d Qz29f6 Qz1d0.

(* The same prior rows serve ordinary admission and the history system call.
   Only the origin of the block allocation depends on the caller. *)
Lemma catalog_entry_prior input ctxt s0 k init p pre bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init init ->reached output_init init p pre ->
prior_withdrawal_catalog pre bo arr pl rows n bs cell ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
entry_cache start pre bs arr ->prior_cache start pre bs bo arr log.
Proof.
intros D start Init To Cat J (hp & world & item & H & Work & Cache & Place & Gap).
destruct Cat as((B & _) & (idx & Journal) & Indexed & top & directory & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & Code & _).
destruct Journal as(_ & key & log0 & _ & _ & _ & K & J0 & _ & _ & Before & End & After & _).
rewrite J in J0;injection J0 as <-.
destruct Indexed as(hp0 & log0 & buf & old & r0 & H0 & J0 & _ & _ & _ & _ & Bl & Group & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
pose proof(initialized_output_storage_order input ctxt s0 k init _ pre bs key D Init To B K)as Order.
exists hp,world,item,old;refine(conj H(conj Work(conj Cache(conj Place(conj _(conj Bl _)))))).
- intros b len Seg;destruct(Gap b len Seg)as[Low|[High _]];unfold segment_apart;lia.
- split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Away);split;[exact Ready|].
intros b len c size Region Sg.
pose proof Work as(Low & _).
pose proof(cache_regions_fit pre hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache b len Region)as(L & _).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)c size).
{ apply Away;[unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in Prefix|-*;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Region as[(-> & ->)|Seg].
+ destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->;lia.
+ destruct(Gap b len Seg)as[Early|[_ Late]];[lia|exact(Late hp old Bl (fun q InQ=>proj1(proj1 Group q InQ)) r I c size Sg)].
Qed.

Theorem system_entry_prior input ctxt s0 k sys lower bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
lower<=clock sys ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
entry_cache start sys bs arr ->prior_cache start sys bs bo arr log.
Proof.
intros D start U P At Time Cat J Cache.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(observed_block_allocation _ _ start sys lower system_after_record M (declaration_base _ _ _ D) U P At Time)
as(other & init & Bo & Init & Ptr0 & To).
exact(catalog_entry_prior input ctxt s0 k init _ sys bs bo arr pl rows n cell log D Init To Cat J Cache).
Qed.
End Qz30f0.

Module Qz30f1.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Lemma sparse_entry_cache (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->w2n bs<=w2n arr ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
block_words_frame s t hp bs ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep (h & world & item & Ptr & Work & Cache & Place & Gap).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg [L R];specialize(Fit b len Reg).
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_ & _ & (h & log & buf & items & r & H0 & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(sparse_frame_block_rows s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.

Theorem ancestor_entry_cache (start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M Run C Before Sep.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold heap_ptr_at in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:has_word en(strlit "offset")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(ancestor_return_word_frame en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
refine(sparse_entry_cache start s (set_locals(locals s)last)bs pl rows n bo arr cell hp hp C Before H _ (N.le_refl _) Dom Byte _ _ Sep).
- unfold heap_ptr_at;cbn[set_locals globals];rewrite(proj1(Effects bs ltac:(lia)));exact H.
- cbn[set_locals globals];now rewrite(proj1(Effects bs ltac:(lia))).
- intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem fresh_entry_cache (start s t:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock s ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call s ->
evaluate(Qz9ab.fresh_tx_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->
entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M B U P Time At Run C Before Cache.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(h & H & Tx & _ & Dom & Byte & Older).
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & _ & _ & T & Ptr & _ & Cap & _).
rewrite Tx in T;injection T as <-.
refine(sparse_entry_cache start s t bs pl rows n bo arr cell h stop C Before H Ptr ltac:(lia) Dom Byte _ _ Cache).
- exact(run_keeps_key _ _ (proj1 fresh_world_check)(Qz9ab.fresh_tx_call,s)
(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_world_check) _ t Run).
- intros a L E _;exact(Older a L E).
Qed.
End Qz30f1.

Module Qz30f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze84.
Import Qze85.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qza12 Qzd7b Qze66 Qzdff.
Import Qza0c Qzf95 Qze32 Qzd80.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz84d.
Import Qz116f.
Import Qzd97 Qzf12 Qzc45.
Import Qz1170 Qz1171.
Import Qzd81 Qz11e9 Qz11a8 Qz11b9 Qz769.

Import Qzd7f Qzd79 Qzd78 Qz145a Qz118b Qz1189 Qz18b2 Qz45e Qz116e Qz150d.

Import Qz18b3 Qz183a Qz1839.
Import Qze0e Qza01.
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
End Qz30f2.

Module Qz30f3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.

Import Qz183a Qz1839 Qz150a Qza0c.

Import Qz1813 Qze0e Qz1529 Qz1580 Qz1537 Qz1591 Qzd12 Qzafd Qzd5 Qzafb Qz1578.
Import panLang.
Import Qzd Qz9a8 Qz9a9 Qz80b.
Local Abbreviation body:=(function_body guestFn_get_code).


Import Qz1888 Qz3075 Qz18b7 Qz30f2 Qz18b6 Qz18b3.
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
Import Qz1830 Qz1887 Qz1493 Qz2be Qz9af Qzd02.
Theorem admission_get_code_links input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body s ->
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
End Qz30f3.

Module Qz30f4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz189e Qz16b7 Qz180c Qzcbd Qz9b0 Qz157f Qz342 Qzd04 Qz9af Qz1493 Qz257 Qz2be Qz131b Qzd6b.
Local Abbreviation body:=(blob_price_body).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example keep_names:writer_keys_ok price_member names body=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz3073 Qz18b3.
Theorem admission_blob_links input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body s ->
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
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzd04.block_pointer_after_init) _ _ _ _ Cs
(proj2 Qzd04.block_pointer_after_init)Full))in Bs.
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
End Qz30f4.

Module Qz30f5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz1899 Qz1898 Qz1897 Qz2d26 Qz1580 Qze0e Qz1493 Qzd02.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control fee_primitive allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz30f3 Qz30f4 Qz3075 Qz18b7 Qz18b3.
Theorem linked_admission_suffix input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out checked_account_tail s ->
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
End Qz30f5.

Module Qz30f6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Qz18a1 Qz2d0d Qz2d12 Qz2d14 Qz188a Qz2226.
Import Qz2d10 Qz2d15 Qz2d17 Qz1847 Qzd44.
Import Qz2d27 Qz2d2a Qz1897 Qz1894.

Import Qz3075 Qz30f5 Qz18b7 Qz18b3.
Theorem price_binding_links input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding p ->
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
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Qz18a1.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qz18a1.check_sender_argument p vs check ls rt C Args Look)).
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
End Qz30f6.

Module Qz30f7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz18a4 Qz18a3 Qz188a Qz19f.
Import Qz2d0e Qz2d10 Qz2d11 Qz1847.
Import Qz2d29 Qz1898 Qz1897.

Import Qz3074 Qz3075 Qz18b7 Qz18b3.
End Qz30f7.

Module Qz30f8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f Qz1756.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qz1894 Qz2d2b Qz2d2c Qz1897.
Import Qz2d36 Qz189a Qz2d0d.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz150d Qz157a Qz1564 Qz9ab Qzd7f Qzd77 Qz1e2 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qza14 Qzb1 Qz1a0 Qz2c1.
Import Qz157b.
Import Qz2d1b Qz1756.
Import Qz2d25 Qz2d24.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Import Qz2dec Qz30f6 Qz18b3.

Import Qz30f7 Qz10f9 Qz5d5.

Import Qz18a1.
Lemma price_child_unique {F}(p x y:state 64 F):
code p=guest_table ->child_run admission_binding p after_check x ->
child_run admission_binding p after_check y ->x=y.
Proof.
intros M A B.
assert(No:forall ls rt,Qz1d0.entry_call p(strlit "check_transaction")tx_args after_check ls rt ->False).
{ intros ls rt (vs & Args & Look & _).
pose proof(mapped_body p _ _ _ _ _ _ _ _ M ProofBatch0076.Qz18a1.check_decl Look)as E.
vm_compute in E;discriminate E. }
unfold admission_binding in A,B.
inversion A;subst;[exfalso;eapply No;eassumption|].
inversion B;subst;[exfalso;eapply No;eassumption|].
match goal with E:Qz1d0.entry_call ?st ?f ?args ?a ?ls ?rt,G:Qz1d0.entry_call ?st ?f ?args ?b ?ms ?sh |- _=>
destruct(call_child_deterministic _ _ _ _ _ _ _ _ _ E G)as[? ?];subst end.
congruence.
Qed.
End Qz30f8.

Module Qz30f9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz18a4 Qz18a3 Qz188a Qz19f.
Import Qz2d0e Qz2d10 Qz2d11 Qz1847.
Import Qz2d29 Qz1898 Qz1897.

Import Qz3074 Qz3075 Qz18b7 Qz18b3.
Theorem second_account_linked_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out after_check p ->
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
destruct ProofBatch0076.Qz18a4.shape_checks as(First & Pure & Slots & Shape).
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
(Qze0d.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(caller_table_links_data p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze0d.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Links)as Live.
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
End Qz30f9.

Module Qz30fa.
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
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Import Qz2d0c Qz18a4 Qz185a Qz10c0 Qz1038 Qz953 Qz188a Qz189f Qz2211.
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
Qz1d0.entry_call caller(edit_name balance)args body ls rt ->
body=sender_edit_body balance /\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C -> S (vs & A & Look & Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold has_word in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as <-|discriminate A].
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as <-;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.


Import Qz3075 Qz18b7 Qz30f4 Qz18b3.
Local Abbreviation watch:=(caller_table_links (F:=HostMemory.HostMemory)).
Theorem admission_edit_links input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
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
End Qz30fa.

Module Qz30fb.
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
Import Qzd7f Qz16b7 Qz12c Qz257 Qz1ef8 Qz1741 Qz180c Qz96 Qzd6c Qzdec Qz281 Qz189e Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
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
End Qz30fb.

Module Qz30fc.
Import Qz342 Qz9f8 Qzd.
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
Import Qz30f4 Qz30fa Qz18b7 Qz3075 Qz505 Qz10bb Qz185a Qz16b7 Qz2be Qz1038 Qz17f3 Qz1564 Qz12c Qzb Qz19f Qz45f Qz5f6 Qz45e Qz24e Qz26 Qzcb4 Qz30c Qzd6c Qz12f2 Qz1d1 Qz1e Qz174d Qz189f Qz1883 Qz2d0c Qz18a4 Qz188a Qz1578 Qz2ef Qz7ca Qz1d0 Qza14 Qza0 Qz30fb Qz2e71 Qz10c0 Qz1e3 Qzf Qz819 Qz2211 Qz2226 Qz1029 Qz15 Qza01 Qz1e2 Qz18b3.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Local Abbreviation edit_name:=Qz30fa.edit_name.
Local Abbreviation allowed:=Qz30fa.allowed.
Local Abbreviation edits_checked:=Qz30fa.edits_checked.
Local Abbreviation edits_bound:=Qz30fa.edits_bound.

Definition fee_links {F} tx log (s:state 64 F):=caller_table_links s /\owner_journal s tx log.

Theorem admission_edit_tracked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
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
End Qz30fc.

Module Qz30fd.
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
Import Qz2e3 Qz257 Qz248 Qz180c Qz177d Qz24e Qzd6c Qz281 Qz1639 Qz509 Qz957 Qz18a4 Qz157b Qz9ab Qz1d0 Qz2e71 Qz162f Qzf Qz1629 Qz848 Qz1a0 Qzffe Qz89e Qzb2e Qz18b3.
Open Scope N_scope.

Local Definition before_fees (p:prog 64):=match p with
| Seq Skip (Dec k _ _ _) => bool_decide(k=strlit "blob_gas_fee")
| _=>false end.
Local Definition pre_fees:=before_mark before_fees(transaction_after_fresh false).
Local Definition fee_calls:=Eval vm_compute in fwd_iter 28(Qz957.callees pre_fees).
Local Definition fee_member f:=List.existsb(fun g=>bool_decide(f=g))fee_calls.
Lemma fee_journal_check:
List.forallb(Qz257.entry_ok journal_key fee_member)(functions guestAst)=true /\
keeps_key journal_key fee_member pre_fees=true /\
List.forallb(excluded_entry before_fees outside_transaction_entry)(functions guestAst)=true /\
checked_spine before_fees outside_transaction_entry(transaction_after_fresh false)=true /\
before_fees second_account_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Theorem admission_zero_journal {F}(pre mid q:state 64 F):
code pre=guest_table ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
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
code pre=guest_table ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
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
End Qz30fd.

Module Qz30fe.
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
Import Qz30f8 Qz2dec Qz30f9 Qzff3 Qz2be Qzd6e Qz17f3 Qz1564 Qzd Qz257 Qzb Qz45f Qz5f6 Qz45e Qz2d24 Qz342 Qz26 Qz30c Qz9af Qzd6c Qz9b0 Qz1d1 Qz1e Qz9f8 Qz174d Qz2d1a Qz2d25 Qz1887 Qz1830 Qz2d04 Qz1894 Qz188a Qz1493 Qz1578 Qz7ca Qz2d2b Qz157b Qz1dd Qz9ab Qz1d0 Qz30fc Qz30fd Qz1e3 Qzf Qz819 Qz2211 Qz2226 Qz15 Qza01 Qz1e2 Qz18b3.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Definition sender_edits_journal (start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
assert(FreshSite:reached Qz15.entry_call start Qz9ab.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qz2d04.admission_after_output as(Closed & Allowed & Bad).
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
End Qz30fe.

Module Qz30ff.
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
Import Qz185a Qz2e3 Qz2be Qz1564 Qz12c Qz257 Qzb Qz5f6 Qz180c Qz45e Qz24e Qz26 Qz1bef Qzd6c Qz8a6 Qz1d1 Qz1e Qz9f8 Qz957 Qz174d Qz1887 Qz1830 Qz18a4 Qz188a Qz18e9 Qz1578 Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz30ea Qz30fc Qz30ec Qz30fe Qz1e3 Qzf Qz819 Qzd44 Qz15 Qza01 Qz1a0 Qz1e2.
Open Scope N_scope.
Local Definition edit_cut:=before_mark environment_mark second_account_tail.
Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(Qz957.callees edit_cut).
Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.
Lemma edit_world_check:
List.forallb(Qz257.entry_ok (strlit "ws") edit_member)(functions guestAst)=true /\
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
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
End Qz30ff.
