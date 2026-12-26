From Candidate Require Import ProofBatch0069 ProofBatch0053 ProofBatch0054 ProofBatch0047 ProofBatch0046 ProofBatch0044 ProofBatch0051 ProofBatch0043 ProofBatch0009 ProofBatch0000 ProofBatch0005 ProofBatch0013 ProofBatch0014 ProofBatch0070 ProofBatch0022 ProofBatch0067 ProofBatch0030 ProofBatch0004 ProofBatch0073 ProofBatch0076 ProofBatch0062 ProofBatch0061 ProofBatch0055 ProofBatch0125 ProofBatch0123 ProofBatch0018 ProofBatch0034 ProofBatch0001 ProofBatch0075 ProofBatch0023 ProofBatch0042 ProofBatch0015 ProofBatch0048 ProofBatch0068 ProofBatch0021 ProofBatch0124 ProofBatch0056 ProofBatch0071 ProofBatch0045 ProofBatch0057 ProofBatch0036 ProofBatch0027 ProofBatch0006 ProofBatch0082 ProofBatch0083 ProofBatch0088 ProofBatch0024 ProofBatch0066 ProofBatch0081 ProofBatch0029 ProofBatch0084 ProofBatch0089 ProofBatch0026 ProofBatch0090 ProofBatch0091 ProofBatch0116 ProofBatch0086 ProofBatch0016 ProofBatch0087 ProofBatch0059 ProofBatch0063 ProofBatch0037 ProofBatch0077 ProofBatch0038 ProofBatch0074 ProofBatch0064 ProofBatch0033 ProofBatch0052 ProofBatch0079 ProofBatch0058 ProofBatch0035 ProofBatch0039 ProofBatch0060 ProofBatch0012 ProofBatch0011 ProofBatch0041 ProofBatch0019 ProofBatch0007 ProofBatch0003 ProofBatch0025 ProofBatch0120 ProofBatch0065 ProofBatch0122 ProofBatch0092 ProofBatch0121 ProofBatch0105 ProofBatch0080 ProofBatch0078 ProofBatch0093 ProofBatch0119 ProofBatch0040 ProofBatch0112 ProofBatch0049 ProofBatch0094 ProofBatch0072 ProofBatch0103 ProofBatch0020 ProofBatch0100 ProofBatch0101 ProofBatch0102 ProofBatch0097 ProofBatch0096 ProofBatch0099 ProofBatch0095 ProofBatch0111 ProofBatch0104 ProofBatch0113.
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
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module Qz3180.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1577 Qz1564 Qzd77 Qz1567 Qzd80 Qzd8c Qza12 Qz9a8 Qz9a9 Qzd7b Qzd79 Qzd78 Qz89e Qzc45 Qz848 Qz84d Qza01 Qz12c Qzb Qza0 Qz1bd Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1a0 Qz80b Qz819.

Local Opaque evaluate guest_table guestAst.

Import Qz158d Qz9cc Qzd0f Qz2c1 Qz84b Qz9a7 Qz849 Qzd8b Qz145a Qzd7a Qzd8a Qzd97 Qz89e Qz3c6 Qz1578 Qz1576 Qzd7f Qzd75 Qza0c Qzc42 Qz9b Qz96.


Import Qz174d Qz18b6 Qz18b3.

Import Qz118b Qz1189 Qz116e Qze32.
Import Qz18b7 Qz317e Qz3169.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Lemma snapshot_record_mark (s t:state 64 F) addr ret :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr [Fit Query] Run.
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
refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s ent fin bs tx (account_snapshot_frame s s ent bs tx En (account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L Le (fun _=>eq_refl) In SlotE Me T K V Fit Query Body).
Qed.
Lemma snapshot_transaction_mark (s t:state 64 F) addr :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr [Fit Query] Run.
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
refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s ent fin bs tx (account_snapshot_frame s s ent bs tx En (account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L Le (ltac:(intro E;discriminate E)) In SlotE Me T K V Fit Query Body).
Qed.
End OrdinaryMarks.
End Qz3180.

Module Qz3181.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Import Qz18b7 Qz3073 Qzd77 Qz1564 Qzd Qz257 Qzb Qz45e Qz26 Qz1e Qz9f8 Qz174d Qz1813 Qz1578 Qz158d Qz2ef Qz7ca Qz1dd Qz1d0 Qza0 Qz3180 Qz316b Qz3169 Qz1e3 Qzf Qz15 Qza01 Qz18b3 Qzd22 Qzd2e Qzaff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem admission_optional_snapshot input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t /\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Lyt:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
set(scan:=fun x:state 64 HostMemory.HostMemory=>withdrawal_scan_catalog x bs pl rows n bo arr tx log buf cell directory floor).
refine(owned_catalog_optional_observer extra (fun u=>Lyt u /\scan u /\caller_table_links u /\account_snapshot s u bs tx)
_ _ _ s t addr rv Ms (conj L(conj C(conj Links(account_snapshot_start s bs tx)))) Q Addr _ Run).
- intros u v Frame (Lu & Cu & W & Snap);split.
+ change(Lyt(state_frame v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(caller_table_links_frame u v Frame W)(account_snapshot_frame s u v bs tx Frame Snap)).
- intros u v key Mu (Lu & Cu & W & Snap) Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_transaction_mark bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark)
(account_snapshot_trans s u v bs tx Snap(snapshot_transaction_mark bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark))))).
- intros u v key r Mu (Lu & Cu & W & Snap) Covered K Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_record_mark bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark)
(account_snapshot_trans s u v bs tx Snap(snapshot_record_mark bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark))))).
- intros u v r Here (Lu & Cu & Live & Snap) Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
destruct(admission_witness_links input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & W).
refine(conj Lv(conj Cv(conj(W Live)(account_snapshot_trans s u v bs tx Snap _)))).
pose proof(proj1 Lu)as(hp & old & fresh & Ptr & _ & Hi & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(active_account_band u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp (proj1 Lu) Ptr
ltac:(change(2701132496<=w2n bs)in SB;lia) Dom Byte _).
intros x Low End;apply(witness_word_kept u v x r (path_code _ _ (proj1 Ms) _ _ Here));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v hp nib x lower r D (reached_trans _ _ _ _ _ _ At Here)
Ptr Hi End Nu ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
Qed.
End Qz3181.

Module Qz3182.
Import Qz316b Qz3181 Qz3169.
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

Import extra.
Import panLang.
Import Qz1813 Qz156d Qzafe Qzc41 Qzdfe Qz1487 Qz45f Qzd Qza27 Qz2c1 Qz2be Qzb1.
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz3073 Qz18b7 Qz18b3.
Theorem admission_account_snapshot input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t /\account_snapshot s t bs tx.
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
destruct(admission_optional_snapshot input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce (caller_table_links_frame s en eq_refl Links) Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved & Snap).
pose proof(caller_table_links_frame z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links mid /\account_snapshot b mid bs tx).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb(conj LbLinks(account_snapshot_start b bs tx))))].
assert(E:reached Qz15.entry_call start empty_sender_call b).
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

split.
2:{ exact(active_account_rows b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp Group Hp
ltac:(change(2701132496<=w2n bs)in SB;lia) Dom Byte (fun a _=>Keep a)). }
refine(older_caller_links b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Gm hp top Hp Top
(proj1 Span) Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold heap_ptr_at in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Keep x Hx). }
destruct Transition as(Lm & Cm & W & More);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
refine(conj Lt(conj Ct(conj(caller_table_links_frame mid t Result W)_))).
exact(account_snapshot_frame s mid t bs tx Result
(account_snapshot_trans s b mid bs tx
(account_snapshot_frame s z b bs tx eq_refl
(account_snapshot_trans s en z bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) Snap)) More)).
Qed.
End Qz3182.

Module Qz3183.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qzd7f Qz3074 Qz30f3 Qz18b7 Qz2be Qzd77 Qz1564 Qzd Qzb Qz45e Qz26 Qz1e Qz9f8 Qz174d Qz1887 Qz1830 Qz2ef Qz7ca Qz1d0 Qzc41 Qza27 Qz1e3 Qzf Qz819 Qz15 Qza01 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

(* An aligned system address lies in the block prefix. The ordinary
   sender proof only needs its 24-byte region and the upper table rows. *)
Lemma history_recipient_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf addr:
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Group Low Bound.
destruct(high_account_layout s bs pl rows n bo arr tx log buf Group)as(_ & Size & Apart).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & _).
assert(Lo:88<=w2n addr)by(unfold sourceBase in Low;lia).
split;[exact Group|split].
- intros hp H b len [Owned|[-> ->]];[exact(Size hp H b len Owned)|].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr G q I b len c k [Owned|[-> ->]] Seg.
+ exact(Apart hp os fs H Bl Tr G q I b len c k Owned Seg).
+ destruct(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k
ltac:(left;do 5 right;split;reflexivity) Seg)as[L|R];change(w2n(n2w 88:word 64))with 88 in *;unfold segment_apart;lia.
Qed.

Theorem history_layout_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
destruct(admission_account_links input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[_ Hi]|[-> ->]];split;lia) Cell Buf ltac:(lia) U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (caller_table_links_frame s account_entry eq_refl Seen)
(allocated_sender_query _ addr Al Fit) eq_refl Get TimeMid)as(Layout & Catalog & Links).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
apply(caller_table_links_frame post t Final).
exact(admission_get_code_links input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out (reached_trans _ _ _ _ _ _ Site CodeSite) Cell Buf Key Arr Layout (withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog) CodeRun
(caller_table_links_frame mid code_entry eq_refl Links)).
Qed.

Theorem history_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(history_layout_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site (history_recipient_layout s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia) ltac:(lia) Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Seen Run Time).
Qed.
End Qz3183.

Module Qz3184.
Import Qz317f Qz3182 Qz3183 Qz3169.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qzd7f Qz3074 Qz30f3 Qz18b7 Qz2be Qzd77 Qz1564 Qzd Qzb Qz45e Qz26 Qz1e Qz9f8 Qz174d Qz1887 Qz1830 Qz2ef Qz7ca Qz1d0 Qzc41 Qza27 Qz1e3 Qzf Qz819 Qz15 Qza01 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem history_layout_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
destruct(admission_account_snapshot input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[_ Hi]|[-> ->]];split;lia) Cell Buf ltac:(lia) U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (caller_table_links_frame s account_entry eq_refl Seen)
(allocated_sender_query _ addr Al Fit) eq_refl Get TimeMid)as(Layout & Catalog & Links & Snap).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
refine(account_snapshot_frame s post t bs tx Final
(account_snapshot_trans s code_entry post bs tx
(account_snapshot_frame s mid code_entry bs tx eq_refl
(account_snapshot_trans s account_entry mid bs tx
(account_snapshot_frame s s account_entry bs tx eq_refl(account_snapshot_start s bs tx)) Snap)) _)).
exact(admission_get_code_snapshot input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out (reached_trans _ _ _ _ _ _ Site CodeSite) Cell Buf Key Arr Layout (withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog) CodeRun
(caller_table_links_frame mid code_entry eq_refl Links)).
Qed.

Theorem history_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(history_layout_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site (history_recipient_layout s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia) ltac:(lia) Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Seen Run Time).
Qed.
End Qz3184.

Module Qz3185.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qzd80 Qzd77 Qzecc Qz174d Qz1887 Qz1830 Qzd8c Qz819 Qz1a0 Qz145a.
Open Scope N_scope.

(* The delegated recipient is copied to a fresh buffer. Use its reservation
   in the message group to frame both sets of rows during code lookup. *)
Lemma history_owned_recipient {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns addr:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
(exists b len,owns b len /\w2n b<=w2n addr /\w2n addr+24<=w2n b+len) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Cover Group (b & len & Own & L & R).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Group)as G.
destruct(high_account_layout s bs pl rows n bo arr tx log buf G)as(_ & Size & Apart).
destruct Group as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Rows & _ & Bounds).
destruct(Bounds b len Own)as(Lo & _ & Hi).
split;[exact G|split].
- intros hp H c k [Owned|[-> ->]];[exact(Size hp H c k Owned)|].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr Gr q I c k x y [Owned|[-> ->]] Seg.
+ exact(Apart hp os fs H Bl Tr Gr q I c k x y Owned Seg).
+ assert(E:old=os).
{ refine(bound_instance_list_unique s h hp bs _ old os B Bl _ _);intros r J.
- exact(proj1(proj1 Rows r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl J)))))).
- exact(proj1(proj1 Gr r (in_or_app _ _ _ (or_introl J)))). }
assert(Fs:fresh=fs).
{ refine(bound_instance_list_unique s h hp tx _ fresh fs T Tr _ _);intros r J.
- exact(proj1(proj1 Rows r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror J)))))).
- exact(proj1(proj1 Gr r (in_or_app _ _ _ (or_intror J)))). }
subst os fs.
destruct(proj2(proj1 Rows q (in_or_app _ _ _ (or_introl I))) b len x y Own Seg)as[A|A];unfold segment_apart;lia.
Qed.
End Qz3185.

Module Qz3186.
Import HostMemory.
Import Qz317d Qz317b Qz166b Qza12 Qz316f.
Import Qz3169 Qz3184.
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
Import Qzd80 Qz18b7 Qz2be Qzd77 Qzd Qzb Qze98 Qzeb6 Qzd7d Qz45e Qz26 Qz1e Qze13 Qz1485 Qz1578 Qz2ef Qz7ca Qz79a Qzeaa Qz1d0 Qza14 Qza0 Qz3183 Qz3185 Qz1e3 Qzf Qz15 Qz918 Qza01 Qz1593 Qz18b3 Qz1567.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

Definition target_step (sys s t:state 64 HostMemory.HostMemory) bs tx arr :=
account_snapshot s t bs tx /\
(account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->owns_kept(instance_segments q)s t).

Lemma target_step_trans sys s u t bs tx arr:
target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros (A & L)(B & R);split;[exact(account_snapshot_trans s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R (account_snapshot_trans sys s u bs tx Seed A) q Clear b len x Seg Cell)
(L Seed q Clear b len x Seg Cell)).
Qed.

Lemma target_step_frame sys s u t bs tx arr:
state_frame t=state_frame u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E (Snap & Carry);split;[exact(account_snapshot_frame s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(state_frame t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.

Lemma target_step_earlier sys s t bs tx arr:
88<=w2n bs ->account_snapshot s t bs tx ->prior_segment_frame s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L & Size & End).
exact(Prior b len x ltac:(lia) Size End Cell).
Qed.

Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->caller_table_links warmed ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
caller_table_links post /\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Active (reached_trans _ _ _ _ _ _ At Entry)))as Hit.
destruct(output_nibble_order input ctxt s0 k out ext ex D Out Hit)as(owner & nib & B & Nib & Above).
destruct Before as(Tables & Before).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
assert(Area:exists b len,owns b len /\w2n b<=w2n key /\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(history_owned_recipient ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own)) Tables Area)as Layout.
pose proof(history_layout_ext_links input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Kept.
pose proof(history_layout_ext_snapshot input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
Clear (account_snapshot_frame sys warmed ex bs tx eq_refl Seed)
(proj1(caller_table_links_frame warmed ex eq_refl Links bs tx Bs Ts)) Call Cut). }
exact(account_snapshot_frame warmed ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) bs tx eq_refl
(account_snapshot_trans warmed ex ef bs tx
(account_snapshot_frame warmed warmed ex bs tx eq_refl(account_snapshot_start warmed bs tx)) Snap)). }
2:{ exact(caller_table_links_frame ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Kept). }
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End Qz3186.

Module Qz3187.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz84d Qz12c Qz96 Qzf0f Qzd8c Qzf Qza12 Qz848 Qz1a0 Qza0c Qz118b Qzd7b Qz89e Qze6a Qze32 Qz145a Qz18b3.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Lemma history_outside_links {F}(s t:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->
message_tables_owning t bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BG & TG & _) Area Same Dom Byte Keep Links b u B U.
change(w2n hp<=scratchStart)in Max.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Same).
pose proof H as Ptr;unfold heap_ptr_at in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=account_index_table) ->
gas_cell s base(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
truncate_row t hp r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
gas_cell s base(record_offset spec)=Word(table_address item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item (in_or_app _ _ _ (or_introl I)))as(Ready & Apart).
assert(Eq:item=r)by(apply(reusable_address_unique s hp hp item r (fresh_instance_is_reusable s hp item Ready)(proj1 Tr));congruence).
subst item;apply(truncate_row_segments s t hp r Tr Dom Byte).
intros x len a Seg (Lo & Hi).
destruct Ready as(Base & Width & Stride & Contents).
pose proof(table_contents_segments _ _ _ _ _ _ Contents Base Stride x len Seg)as(_ & _ & Cap).
destruct(Apart fence (w2n first-w2n fence) x len Area Seg);apply Keep;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists hp,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r (or_introl(conj eq_refl I))Sr Tr)]].
- unfold heap_ptr_at in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists hp,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Keep;[exact Val| |]].
all:rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj(Row bs account_index_table q (or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb) Wb).
Qed.
End Qz3187.

Module Qz3188.
Import Qz316f.
Import Qz3169 Qz316a Qz96 Qzdff Qz145a Qz819.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd80 Qzd77 Qz159b Qz12c Qz4f8 Qz258 Qzeb3 Qze96 Qzed3 Qz96 Qz136 Qz1e Qz7ca Qz79a Qz1dd Qzeaa Qz1d0 Qz3187 Qzd8c Qzf Qz15 Qz18b3 Qz1567.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context (owns:word 64->N->Prop).
Hypothesis Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:handler_frame_cells child.
Hypothesis Fr:frame_record child.
Hypothesis Link:gas_cell en child 112=Word msg.

Local Lemma dispatch_link_frame (s t:state 64 F) p res depth:
call_global_check (strlit "heap_ptr")(preserves_key (strlit "heap_ptr") depth)p=true ->
reached dispatch_body en p s ->
message_tables_owning s bs tx msg fence first owns ->
message_tables_owning t bs tx msg fence first owns ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros Check At G New Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
pose proof(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound (strlit "heap_ptr") depth) p Check s t _
(path_code _ _ (proj1 M) _ _ At) Run)as EqHeap.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intro Links.
assert(OutsideWords:forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a).
{ intros a Old Outside.
apply Keep;[exact Old| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
}
split.
- exact(history_outside_links s t bs tx msg fence first owns G New (Cover _ _ (or_intror(conj eq_refl eq_refl))) EqHeap Domain Byte OutsideWords Links).
- split.
2:{ intros b len x L Size Fit Cell.
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Max;unfold contained_word in Cell;apply OutsideWords;lia. }
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _ & _ & Bl & _ & _ & Gr & _).
change(w2n h<=scratchStart)in Max.
refine(kept_account_snapshot s t bs tx h os Domain Byte Bl _ _).
+ intros i J;unfold gas_cell;apply OutsideWords;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
+ intros r I;assert(A0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Gr r A0)as(R & Away).
pose proof(fresh_instance_is_reusable s h r R)as Ready.
split;[exact Ready|].
intros b len x Seg Cell.
destruct Ready as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s h _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End0).
destruct(Away fence (w2n first-w2n fence)b len (Cover _ _ (or_intror(conj eq_refl eq_refl))) Seg);
unfold contained_word in Cell;apply OutsideWords;lia.
Qed.
Theorem history_result_links (s t:state 64 F):
reached dispatch_body en delegated_result_tail s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(delegated_result_tail,s)=(None,t) ->
caller_table_links s ->message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros At G Bound Run Links.
destruct(delegated_result_catalog_before en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link s t At G Bound Run)as(New & C).
split;[exact New|split;[exact C|]].
refine(dispatch_link_frame s t delegated_result_tail _ 0 ltac:(vm_compute;reflexivity) At G New Run _ Links).
intros a Below Outside Above;refine(delegated_result_away en child msg a (memory s a) M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i [<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem history_final_links (start s t:state 64 F) lower rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start dispatch_body en ->
reached dispatch_body en after_delegation_test s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links s ->message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time Links.
destruct(final_dispatch_catalog_before en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link start s t lower rv Mapped Base Un Saved AtDispatch At G Bound Run Time)as(New & C).
split;[exact New|split;[exact C|]].
refine(dispatch_link_frame s t after_delegation_test _ 6 ltac:(vm_compute;reflexivity) At G New Run _ Links).
intros a Low Outside _.
exact(final_dispatch_heap_word start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia)) Run Time).
Qed.
End DispatchCatalog.
End Qz3188.

Module Qz3189.
Import Qz3169.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd7f Qzd80 Qz18b7 Qz2be Qzd77 Qz12c Qzd Qz4f8 Qze9e Qzb Qze96 Qz45f Qzd7d Qz45e Qz136 Qz26 Qz1bd Qz1e Qze13 Qz2ef Qz7ca Qz36b Qze8f Qz79a Qzeb1 Qz1d0 Qza14 Qza0 Qz3170 Qz3186 Qz3188 Qzd8c Qz1e3 Qzf Qz15 Qza01 Qz1594 Qz18b3 Qz1567.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
has_word post(strlit "msg")msg ->message_warm_handle post child msg ->
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot post msg 152 first ->message_tables_owning post bs tx msg fence first base ->caller_table_links post ->
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome false rv,resumed) ->
caller_table_links ended /\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(history_copy_links post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase (path_mapped _ _ _ _ Md Post) Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate & last & Gate & Exit & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
caller_table_links s ->target_step sys post s bs tx arr ->caller_table_links ended /\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(history_final_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_ & _ & Kept & Step & Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr (eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap (target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(caller_table_links_frame last ended (eq_trans Return Exit) Kept). }
destruct Cases as[((At & Eval) & WarmGate & Catalog & L & SkipSnap & SkipKeep)|
(end_arm & key & stop & warmed & fin & Warmed & WarmRun & ArmFrame & Address & Al & Low & Room & WarmTables & Before & Good & WarmSnap & WarmKeep & AfterArm & Eval)].
- exact(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval L (target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(reached_trans _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room Low Good WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & Links & ExtSnap).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(history_result_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables & AfterCatalog & Held & ResultSnap & ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr (target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(caller_table_links_frame tail end_arm Frame Held)|exact EndSnap].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qz3189.

Module Qz318a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1590 Qz1578 Qz1592 Qz1567 Qzebd Qz1564 Qzd80 Qze13 Qzecd Qz79a Qzecc Qzd77 Qza01 Qz2be Qz26 Qz45e Qzc41 Qza27 Qza0 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Import Qz1593 Qz3133.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

(* As in SystemOwnedCatalogExtCode, but only the dispatch itself has to finish by the cut.
   The enclosing system call may still be running. *)
Theorem system_owned_catalog_ext_code_before_local input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(system_owned_catalog_account_before input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(output_active_catalog_get_code_before input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words_local input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_before_same_frame post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qz318a.

Module Qz318b.
Import HostMemory.
Import Qz317d Qz317b Qz166b Qza12 Qz316f.
Import Qz3169 Qz3184.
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
Import Qzd80 Qz18b7 Qz2be Qzd77 Qzd Qzb Qze98 Qzeb6 Qzd7d Qz45e Qz26 Qz1e Qze13 Qz1485 Qz1578 Qz2ef Qz7ca Qz79a Qzeaa Qz1d0 Qza14 Qza0 Qz3183 Qz3185 Qz1e3 Qzf Qz15 Qz918 Qza01 Qz1593 Qz18b3 Qz1567.
Import Qz3186 Qz318a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

(* As in ReceiptHistoryDelegatedLinks, but only the dispatch itself has to finish by the cut.
   The enclosing system call may still be running. *)
Theorem history_delegated_links_local input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->caller_table_links warmed ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
caller_table_links post /\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before_local input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Active (reached_trans _ _ _ _ _ _ At Entry)))as Hit.
destruct(output_nibble_order input ctxt s0 k out ext ex D Out Hit)as(owner & nib & B & Nib & Above).
destruct Before as(Tables & Before).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
assert(Area:exists b len,owns b len /\w2n b<=w2n key /\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(history_owned_recipient ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own)) Tables Area)as Layout.
pose proof(history_layout_ext_links input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Kept.
pose proof(history_layout_ext_snapshot input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
Clear (account_snapshot_frame sys warmed ex bs tx eq_refl Seed)
(proj1(caller_table_links_frame warmed ex eq_refl Links bs tx Bs Ts)) Call Cut). }
exact(account_snapshot_frame warmed ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) bs tx eq_refl
(account_snapshot_trans warmed ex ef bs tx
(account_snapshot_frame warmed warmed ex bs tx eq_refl(account_snapshot_start warmed bs tx)) Snap)). }
2:{ exact(caller_table_links_frame ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Kept). }
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End Qz318b.

Module Qz318c.
Import Qz3169.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd7f Qzd80 Qz18b7 Qz2be Qzd77 Qz12c Qzd Qz4f8 Qze9e Qzb Qze96 Qz45f Qzd7d Qz45e Qz136 Qz26 Qz1bd Qz1e Qze13 Qz2ef Qz7ca Qz36b Qze8f Qz79a Qzeb1 Qz1d0 Qza14 Qza0 Qz3170 Qz3186 Qz3188 Qzd8c Qz1e3 Qzf Qz15 Qza01 Qz1594 Qz18b3 Qz1567.
Import Qz3189 Qz318b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* As in ReceiptHistorySuffixLinks, but only the dispatch itself has to finish by the cut.
   The enclosing system call may still be running. *)
Theorem history_suffix_links_local input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
has_word post(strlit "msg")msg ->message_warm_handle post child msg ->
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot post msg 152 first ->message_tables_owning post bs tx msg fence first base ->caller_table_links post ->
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome false rv,resumed) ->
caller_table_links ended /\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(history_copy_links post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase (path_mapped _ _ _ _ Md Post) Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate & last & Gate & Exit & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
caller_table_links s ->target_step sys post s bs tx arr ->caller_table_links ended /\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(history_final_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_ & _ & Kept & Step & Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr (eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap (target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(caller_table_links_frame last ended (eq_trans Return Exit) Kept). }
destruct Cases as[((At & Eval) & WarmGate & Catalog & L & SkipSnap & SkipKeep)|
(end_arm & key & stop & warmed & fin & Warmed & WarmRun & ArmFrame & Address & Al & Low & Room & WarmTables & Before & Good & WarmSnap & WarmKeep & AfterArm & Eval)].
- exact(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval L (target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(reached_trans _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links_local input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room Low Good WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & Links & ExtSnap).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(history_result_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables & AfterCatalog & Held & ResultSnap & ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr (target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(caller_table_links_frame tail end_arm Frame Held)|exact EndSnap].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qz318c.

Module Qz318d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12c Qzd Qz2e6 Qz136 Qzc4 Qz1ba0 Qz7ca Qz375 Qz1c62 Qz1ee8 Qz1dd Qz1d0 Qza0 Qz312 Qz37b Qzf Qz15 Qz13c7 Qz95e Qz787 Qz1ee9.

Open Scope N_scope.

Import Qz1eea Qz1b40 Qz1b3f Qz782 Qz791 Qz3ba Qz4f8 Qz13c3 Qz13c4 Qz876 Qz1b41 Qze6e Qz79a Qz1e Qz26 Qz2ef Qz30f Qz13cc.

Import Qzda0 Qzee1 Qz1cb9.
Import Qz1b4a Qz788.
Import Qz1eeb.
(* The transfer frame of a busy root prologue at one cut. The cut is tested at the
   launch x and at the exit fin of the prologue. *)
Definition timed_transfer_sites {F}(start:state 64 F)(cut:N):=
forall x en r fin ev rec msg,
cut<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
reached Qz15.entry_call start prologue en ->state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->prologue_exit r ->cut<=clock fin ->
gas_cell en ev 112=Word msg ->~quiet_transfer en msg ->
transfer_above_cursor en.

Lemma timed_transfer_sites_up {F}(start:state 64 F) low high:low<=high ->timed_transfer_sites start low ->timed_transfer_sites start high.
Proof.
intros Le Sites x en r fin ev rec msg Cut Origin Site Frame Root Fr Floor Gap Run End Time Ptr Busy.
exact(Sites x en r fin ev rec msg ltac:(lia)Origin Site Frame Root Fr Floor Gap Run End ltac:(lia)Ptr Busy).
Qed.
End Qz318d.

Module Qz318e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz96 Qz86f Qz1f78 Qz18dd Qzf20 Qz34e Qz2c4 Qz257 Qzddd Qz7ca Qz9f4 Qzdde Qz12c Qz2e4 Qz1d0 Qz1dd Qz15 Qza1 Qz1e Qzf Qzd Qz2ef Qz34c Qz1d6 Qz1a0 Qz9c Qz9b Qz26 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1ffd Qz9f5 Qz3ba Qz30c Qzd9f Qz37d Qz85b.
Import Qz1fff Qz9eb.
Import Qz2000 Qz2002.
Import Qz1e3 Qz2003 Qz2008 Qz2c8d Qz1dc9 Qz1ebe Qz1b3f Qz4f8 Qz36b Qzec0 Qz209 Qze0d Qz18ce Qz1773 Qz18cb Qz1e5f Qz1dc7 Qz85c Qz1029 Qz30f Qz1f78.

Theorem prepared_recipient_key input ctxt s0 k prep depth entry lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
ordinary_open_recipients start(lower+1) ->reached Qz15.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep depth_prepare depth ->memory_globals depth=memory_globals prep ->reached depth_prepare depth deleg_body entry ->
recipient_key_below entry.
Proof.
intros D start U P Cases At Time Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At Step)as Depth;pose proof(path_mapped _ _ _ _ M Depth)as Md.
destruct(preparation_returned_open start prep (proj1 M) At)as(o & ls & rt & ev & t & arg & Ro & Enter & Run & Eq & _).
assert(T:lower<=clock t)by(now rewrite Eq in Time).
destruct(opened_root_layout input ctxt s0 k o ls rt t ev lower D U P Ro Enter Run T)as(_ & Fr & Ev & _).
assert(Active:active_child prep ev)by(rewrite Eq;exact Ev).
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P At Time Active)as(msg & Message & _).
assert(ActiveDepth:active_child depth ev)by(unfold active_child;rewrite(f_equal snd Same:globals depth=globals prep);exact Active).
assert(Link:gas_cell depth ev 112=panSem.Word msg)by(unfold gas_cell;rewrite(f_equal fst Same:memory depth=memory prep);exact Message).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth ev _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(delegation_requires_authorizations depth entry ev msg Md ActiveDepth Cells Link Visit)as(te & cnt & Env & Count & Pos).
pose proof(prepared_positive_recipient input ctxt s0 k prep depth lower ev msg te cnt D U P Cases At Time Same ActiveDepth Link Env Count Pos)as Words.
pose proof(depth_recipient_seed depth entry ev msg Md ActiveDepth (scalar_frame_access depth ev 112 Md Fr ltac:(lia) eq_refl) Link Visit Words)as Seed.
exact(initialized_recipient_key input ctxt s0 k entry D (reached_trans _ _ _ _ _ _ Depth Visit)Seed).
Qed.
End Qz318e.

Module Qz318f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e7e Qz1eb7 Qz1eb4 Qz1e7c Qz1e5f Qz1ef3 Qz1ef1 Qz1dc7 Qz85c Qz1e7d Qz1e7a Qz1eb6 Qzd80 Qze0e Qzd77 Qzf20 Qz15 Qz1dd Qz1d0 Qz1029 Qz125c Qzd Qzf Qzb Qz1038 Qza01 Qz30f.
Open Scope N_scope.

(* One catalog at the reached reader supplies both its runtime rows and the frame for the
   local authorization tables. Only the code reader needs the key-buffer region. *)
Definition reader_catalogs {F}(en:state 64 F):=forall gate g u,
lreach deleg_body en after_set_for gate ->reached after_set_for gate(bodyof g)u ->
(In g account_mark_names \/ g=strlit "get_code") ->
exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second /\
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u (fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).

Lemma reader_catalog_registrations {F}(en:state 64 F):
code en=guest_table ->reader_catalogs en ->gate_reader_inputs en /\account_mark_registration en /\code_mark_registration en.
Proof.
intros C Cats.
split.
- intros gate w d Pre Order W D;split.
+ intros g u I At.
destruct(Cats gate g u Pre At(or_introl I))as(w' & d' & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & W' & D' & Layout & _).
unfold has_word in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as <-;injection D' as <-.
eapply layout_query_registration;exact Layout.
+ intros u hp a b At Ptr Pair.
rewrite <-get_code_query_body in At.
destruct(Cats gate (strlit "get_code") u Pre At(or_intror eq_refl))as(w' & d' & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & W' & D' & Layout & Regions).
unfold has_word in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as <-;injection D' as <-.
eapply layout_registered_code_rows;[exact Layout|exact(Regions eq_refl)|exact Ptr|exact Pair].
- split.
+ intros g u I At.
destruct(delegation_reader_after_gate en u _ C At(or_introl(ex_intro _ g(conj I eq_refl))))as(gate & Pre & Sub).
destruct(Cats gate g u Pre Sub(or_introl I))as(w & d & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & _ & _ & Layout & _).
destruct Layout as(h & a & b & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
exists bs,tx,msg,fence,first,owns;exact(proj1 Scan).
+ intros u At;destruct(delegation_reader_after_gate en u _ C At(or_intror eq_refl))as(gate & Pre & Sub).
rewrite <-get_code_query_body in Sub.
destruct(Cats gate (strlit "get_code") u Pre Sub(or_intror eq_refl))as(w & d & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & _ & _ & Layout & Regions).
destruct Layout as(h & a & b & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
exists bs,tx,msg,fence,first,owns,64;split;[exact(proj1 Scan)|split;[apply(Regions eq_refl);left;apply active_key_region|lia]].
Qed.

Import Qz1ef2 Qz1eee Qz1eed Qz1e0a Qz1dcc Qzd6c Qz1773 Qz1dd9 Qz1ddb Qz1de7 Qz26 Qz1e Qz1e3.
Import finite_map.
End Qz318f.

Module Qz3190.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.

Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.
Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1e07 Qz1de7 Qz1e08 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz1e09 Qzec6 Qz34e Qz310 Qz342 Qz255 Qz987 Qzc4 Qzd8d Qza0f Qz1dbf Qz1700 Qz1265 Qz988 Qzd81 Qz12dc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz96 Qz86f Qz1f78 Qz18dd Qzf20 Qz34e Qz2c4 Qz257 Qzddd Qz7ca Qz9f4 Qzdde Qz12c Qz2e4 Qz1d0 Qz1dd Qz15 Qza1 Qz1e Qzf Qzd Qz2ef Qz34c Qz1d6 Qz1a0 Qz9c Qz9b Qz26 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1ffd Qz9f5 Qz3ba Qz30c Qzd9f Qz37d Qz85b.

Import Qz2000.
Import Qz2003 Qz2c8d Qz1dc9 Qz1ebe Qz1b3f Qz4f8 Qz36b Qzec0 Qz209 Qze0d Qz18ce Qz18cb Qz85c Qz1029 Qz30f Qz1f78.

Import Qz45f Qz5e2 Qz350 Qz2c8b Qz2007 Qz2002 Qz5dd Qz1fff Qz4b6 Qz353 Qz1db Qz351 Qz9eb.
Import Qz318e Qz1eb4 Qz1e7c Qz1e7d Qz1e7a Qz1dcc Qzd6c Qz1773 Qz1e7e Qz1e3 Qz125c Qz2005 Qzd80 Qzd77.

Import Qzd85 Qz318f Qz2008 Qz1eb3 Qz1eb5 Qz1eb7 Qz1eed Qz1e0a Qz1e5f Qz1dc7.
Local Opaque evaluate guest_table guestAst.
(* prepared_writer_sites with the cut at the writer's own entry.  The
   preparation being above the cut says nothing about a writer reached later
   in set_delegation, and the loop invariant is known only up to completed
   steps above the cut. *)
Definition timed_mutation {F}(lower:N):mutation_guard F:=
fun s written claim=>lower<=clock s ->initialized_journal_at s written ->claim.


(* The old part on destroy_storage asked for registered_destroy_entry, whose
   linked rows for every transaction table the loop invariant does not carry.
   The transaction storage is empty throughout set_delegation, so the timed
   form asks for that; OpusArrayDestroyQuiet shows that no journal deletion and
   no destruction mark is then reached inside destroy_storage. *)
(* The old first part carries an arbitrary layout from the gate to the reader.
   Its only use builds reader_catalogs, which asks for some layout at the
   reader, so the timed form asks for that directly. *)
Definition timed_reader_catalogs {F}(lower:N)(en:state 64 F):=forall gate g u,
lreach deleg_body en after_set_for gate ->reached after_set_for gate(bodyof g)u ->lower<=clock u ->
(In g account_mark_names \/g=strlit "get_code") ->
exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second /\
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Definition timed_warm_registration {F}(lower:N)(en:state 64 F):=forall site u xs b ls rt,
reached deleg_body en site u ->calls_here site(strlit "warm_address")xs ->
Qz1d0.entry_call u(strlit "warm_address")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in lower<=clock e ->
exists hp child warm,heap_ptr_at e hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\gas_cell e child 168=Word(table_address warm) /\
reusable_instance_ready e hp warm /\
(forall gate written second a d,lreach deleg_body en after_set_for gate ->lreach after_set_for gate site u ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
forall row,List.In row [auth_row written a;auth_row second d] ->apart_from(instance_segments row)warm).






(* At cut 0 the timed parts are the untimed inputs of delegation_catalog_rows,
   with the empty storage in place of the linked rows at destroy_storage. *)
End Qz3190.

Module Qz3191.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import list.
Import pan_commonProps.
Import words.
Import alignment.
Import lemmas.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz1dc3 Qz1dc4 Qz1700 Qz1038 Qz15 Qz1c9f Qz102a Qz1c9c Qz1c9b Qz180c Qz45f Qz26 Qzc7 Qz1dc5 Qz1dc8 Qz953 Qz1dc9 Qz1dde Qz81e Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz487 Qze0d Qz2e9 Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz2da Qz79b Qz1974 Qz1de7 Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a Qz1e79 Qz1dad Qz18fb Qz969 Qz4a1 Qz192f Qzefb Qz1ca2 Qz795 Qz428 Qz45d Qz5ef Qz45c Qza01 Qz150d Qzd71 Qzd5b Qz45e Qz1564 Qzd7f Qz1508 Qz1532 Qz145a Qz150a Qz1459 Qzd78 Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef Qz1568 Qze00 Qze01 Qze03 Qz14aa Qz3c6 Qz13fc Qz14fe Qz14fd Qzdff Qz14d4 Qz84d Qz84b Qz1566 Qz14ff Qz176e Qz18b8 Qz18bc Qz18c8 Qz18c6 Qz1906 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz1e90 Qz1a7c Qz1dac Qz17de Qzd75 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz1e Qz1791 Qzfc9 Qze32 Qz847 Qz483 Qz87b Qzd Qzf12 Qz7f5 Qz17d9 Qza1 Qz1265 Qzf Qzd8d Qz1dd Qz1a0e Qzd7b Qzc45 Qz1bd Qz848 Qz89e Qz163e Qze93 Qz49e Qz49f Qz125c Qz1cae Qz306 Qz309 Qz463 Qz30c Qz30a Qz30f Qz5d8 Qz633 Qz1ee Qz248 Qz459 Qz464 Qz1248 Qz1029 Qz2ef Qz1e3 Qz1d0 Qz1e8d Qz18bb Qz988 Qzdee Qzd6c Qzd77 Qz96 Qz190a Qzd80 Qz12c Qz505 Qzd7d Qz81c Qzf20 Qz1a7b Qzdfe Qz1e8a Qz190f Qz1e8f Qz1ea8 Qz1ea6 Qz1ea9 Qz432 Qz1857 Qz1ea1 Qz1901 Qz18c5 Qz2cbe Qz1e91 Qzd81 Qza0f Qza12 Qzf0f Qz1e92 Qz1e8e Qz1dc7 Qza0 Qz1e7a Qz1ea7 Qz1eaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* The publication of a code hash in set_code, from a ready destination row.
   The delegation loop knows instance_ready for the row of the code updates,
   not the links that publication_registration asks for.  A journalled write
   needs only readiness, as registered_account_jset does for the accounts. *)
Local Abbreviation publish:=(function_body guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Local Abbreviation code_body:=(function_body guestFn_set_code).
Definition ready_transaction_target {F}(s:state 64 F)(dst:word 64):=
exists hp row,heap_ptr_at s hp /\table_address row=dst /\instance_ready s hp row.
Lemma ready_journal_target {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s h ->heap_ptr_at t top ->
w2n h<=w2n top ->owns log journal_bytes ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->ready_transaction_target s dst ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t h log ->
strong_transaction_target t spec dst.
Proof.
intros(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) H T Span Own Member Field (h1 & row & H1 & Addr1 & Rdy) Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as <-.
pose proof(eq_trans(eq_sym Hp)H1)as Equal;injection Equal as <-.
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(q=row)by(apply(reusable_address_unique s hp hp q row Rq(fresh_instance_is_reusable s hp row Rdy));congruence).
subst q.
assert(After:instance_ready t top row).
{ apply(ready_frame s t hp top row Rdy Span Dom Byte).
intros b len a Seg [Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold segment_apart in Far;lia. }
right;intros p item Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as <-.
assert(item=row)by(apply(reusable_address_unique t top top item row Item(fresh_instance_is_reusable t top row After));congruence).
subst item;exact After.
Qed.
Theorem registered_ready_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
ready_transaction_target s dst ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->reg s ->
evaluate(publish,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg Ms Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Member Off Slot Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(returning_jset_writer publish s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value (reached_root _ _) Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Jown Nm Dom Byte Write)as Ren.
assert(Strong:strong_transaction_target en spec dst).
{ exact(ready_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) Ptr Top (proj1 Span)
Jown Member Slot Ready Dom Byte Write). }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(registered_transaction_published_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base (path_mapped _ _ _ _ Ms Visit) Ren Member Strong Field (proj1 Query)(proj2 Query) T K V Exec)as(_ & RF & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
Definition ready_publication_registration {F}(en:state 64 F)written second tx dst key:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
ready_transaction_target en dst /\owned_query 32 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.

Theorem ready_publication_preserves_pair {F}(en t:state 64 F)written second tx tab key val rv:
mapped en ->w2n written<=w2n second ->
authorization_tables en written second ->ready_publication_registration en written second tx tab key ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->has_word en(strlit "value")val ->
gas_cell en tx 48=Word tab ->evaluate(publish,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Order (hp & a & d & H & A & Cap & Group) Reg Tab Key Val Slot Run.
destruct(Reg hp a d H Group)as(bs & pl & rows & n & bo & arr & log & buf & ws & dir & floor & msg & fence & first
& packet & stop & owns & R & Linked & Owned & Included & Names & Bounds & Before & Cover).
destruct(registered_ready_jset en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns code_row tab key val rv
M Included Names Bounds ltac:(unfold tx_rows;cbn[List.In];tauto) ltac:(cbn;lia) Slot
Linked Owned Tab Key Val R Run)as((Final & _) & Keep).
destruct publish_frontier_checks as(Mark & Pure & No).
destruct Final as(top & os & fs & ws0 & Ptr & Al & Max & _).
assert(Init:allocated_through(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(resuming_marked_heap_floor _ _ _ _ _ (proj1 M) Mark Pure No Init Run Logic.I)as(h & P & Size).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);apply(group_data_frame en t hp top _ _ Group(proj1 Size) D B).
intros row c k cell I Seg In;destruct(Cover row I c k Seg)as(b & len & O & L & U).
apply(Keep b len cell O);destruct In as(Lo & Hi).
- unfold contained_word;lia.
- pose proof(proj1(instance_span en hp row c k (proj1(proj1 Group row I)) Seg))as Low.
destruct I as[<-|[<-|[]]];cbn [auth_row table_address]in Low;lia.
Qed.
Theorem ready_code_updates_preserve_pair {F}(en t:state 64 F)written second tx ptr n hash rv:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
has_word en(strlit "h")hash ->has_word en(strlit "code")ptr ->has_word en(strlit "code_len")n ->
(forall x tab,reached set_code_updates en publish x ->has_word x(strlit "key")hash ->gas_cell x tx 48=Word tab ->
ready_publication_registration x written second tx tab hash) ->
(forall x,reached set_code_updates en(function_body guestFn_get_account)x ->
query_layouts (function_body guestFn_get_account)x written second) ->
(forall x,reached set_code_updates en(function_body guestFn_modify_state_commit)x ->commit_registration x written second) ->
authorization_tables en written second ->evaluate(set_code_updates,en)=(Some(panSem.Return rv),t) ->
authorization_tables t written second.
Proof.
intros M Base Order Ts Hash Code Len Pub Get Commit Pair Run.
refine(placed_code_updates en (fun v=>authorization_tables v written second) tx ptr n hash M _ _ _ _ _ t rv Ts Hash Code Len Run Pair).
- intros x y E;change(authorization_tables (state_frame x) written second ->authorization_tables (state_frame y) written second);now rewrite E.
- intros x(h & a & d & H & A & Cap & _);eauto.
- intros x y h top _ Fr _ Live.
exact(authorization_tables_frame x y written second h top Live (table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi) Order).
- intros x y v tab desc Visit Tab K V Slot Live Ev.
exact(ready_publication_preserves_pair x y written second tx tab hash desc v (path_mapped _ _ _ _ M Visit)Order Live
(Pub x tab Visit K Slot) Tab K V Slot Ev).
- intros b x y v [->| ->] Visit _ Live Ev.
+ exact(returned_getter_pair x y written second v (path_mapped _ _ _ _ M Visit)
(eq_trans(path_base_address _ _ _ _ Visit)Base) Order Live (Get x Visit)Ev).
+ exact(commit_preserves_pair x y written second v (path_mapped _ _ _ _ M Visit)Order Live (Commit x Visit)Ev).
Qed.
Theorem ready_set_code_preserves_pair {F}(start en t:state 64 F)written second tx ptr n r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start code_body en ->
w2n sponge_frontier<=w2n written ->w2n written<=w2n second ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->has_word en(strlit "code")ptr ->has_word en(strlit "code_len")n ->
(forall u x tab hash,reached code_body en set_code_updates u ->has_word u(strlit "h")hash ->reached set_code_updates u(function_body guestFn_jset)x ->has_word x(strlit "key")hash ->
gas_cell x tx 48=Word tab ->ready_publication_registration x written second tx tab hash) ->
(forall x,reached code_body en(function_body guestFn_get_account)x ->query_layouts (function_body guestFn_get_account)x written second) ->
(forall x,reached code_body en(function_body guestFn_modify_state_commit)x ->commit_registration x written second) ->
authorization_tables en written second ->evaluate(code_body,en)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Base Visit Low Order Ts Code Len Pub Get Commit Pair Run Good.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pair as(hp & a & d & H & A & Cap & G).
destruct(placed_code_hash en t hp n _ _ _ rv Me H Cap Len(reached_set_code_workspace start en M Base Visit)Run)
as(u & fin & At & Hash & Narg & Names & Ptr & Room & Keys & Dom & Byte & Mem & Rest & Back).
assert(Live:authorization_tables u written second).
{ refine(authorization_tables_frame en u written second hp _ Pair H Ptr (aligned_heap_next _ _) ltac:(lia) Dom Byte _ Order).
intros c L U;apply Mem;lia. }
change(authorization_tables(state_frame t) written second);rewrite Back.
refine(ready_code_updates_preserve_pair u fin written second tx ptr n hp rv (path_mapped _ _ _ _ Me At)
(eq_trans(path_base_address _ _ _ _ (reached_trans _ _ _ _ _ _ Visit At))Base) Order _ Hash _ Narg _ _ _ Live Rest).
+ rewrite Keys;[exact Ts|cbn;tauto].
+ unfold has_word;rewrite Names by discriminate;exact Code.
+ intros x tab V K Slot;exact(Pub u x tab hp At Hash V K Slot).
+ intros x V;exact(Get _ (reached_trans _ _ _ _ _ _ At V)).
+ intros x V;exact(Commit _ (reached_trans _ _ _ _ _ _ At V)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (code_body,en)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach _ _ (proj1 code_avoids_evm) code_body en _ _ (proj1 Me)(proj2 code_avoids_evm) At)as Bad;discriminate Bad.
Qed.
End Qz3191.

Module Qz3192.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import words.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1038 Qz1c9f Qz102a Qz248 Qz459 Qz1c9c Qz1c9b Qz180c Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz953 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza0 Qz487 Qz2e9 Qz256 Qz1de6 Qz79d Qz85e Qz5bd Qz2da Qz79b Qz1974 Qz1e07 Qz1de7 Qz1e08 Qz17de Qze32 Qz1791 Qzd75 Qz1e09 Qzec6 Qz310 Qz342 Qz255 Qz987 Qzc4 Qzd8d Qza0f Qz1dbf Qz1700 Qz1265 Qz988 Qzd81 Qz12dc Qz96 Qz86f Qz18dd Qzf20 Qz34e Qz2c4 Qz257 Qzddd Qz7ca Qz9f4 Qzdde Qz12c Qz2e4 Qz1d0 Qz1dd Qz15 Qza1 Qz1e Qzf Qzd Qz2ef Qz34c Qz1d6 Qz1a0 Qz9c Qz9b Qz26 Qzb Qz1ffd Qz9f5 Qz3ba Qz30c Qzd9f Qz37d Qz85b Qz2000 Qz2003 Qz2c8d Qz1dc9 Qz1ebe Qz1b3f Qz4f8 Qz36b Qzec0 Qz209 Qze0d Qz18ce Qz18cb Qz85c Qz1029 Qz30f Qz1f78 Qz45f Qz5e2 Qz350 Qz2c8b Qz2007 Qz2002 Qz5dd Qz1fff Qz4b6 Qz353 Qz1db Qz351 Qz9eb Qz318e Qz1eb4 Qz1e7c Qz1e7d Qz1e7a Qz1dcc Qzd6c Qz1773 Qz1e7e Qz1e3 Qz125c Qz2005 Qzd80 Qzd77 Qzd85 Qz318f Qz2008 Qz1eed Qz1e0a Qz1e5f Qz1dc7 Qz1eb3 Qz1eb7 Qz1eb5 Qz1e8e Qz1ea7 Qz1ea1 Qz3190 Qz3191.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* timed_writer_sites with the ready form of the publication claim: the row of
   the code updates is instance_ready, instead of linked, at the journalled
   write inside set_code.  Every other claim is the one of
   OpusArrayTimedWriters. *)
Definition ready_publication_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz1d0.entry_call u(strlit "set_code")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e set_code_updates v ->has_word v(strlit "h")hash ->
reached set_code_updates v(function_body guestFn_jset)x ->has_word x(strlit "key")hash ->
gas_cell x tx 48=Word tab ->guard x written(ready_publication_registration x written second tx tab hash)) /\
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).

Definition ready_writer_inputs_with {F}(guard:mutation_guard F)(lookup:lookup_evidence F)(query:query_evidence F)(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
forall site f xs,authorization_writer f=true ->fee_entry f=false ->calls_here site f xs ->
f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code") then lookup after_set_for gate site xs written second
else if bool_decide(f=strlit "htab_set") then True
else if bool_decide(f=strlit "recover_authority") then True
else if account_query f then account_query_with query after_set_for gate site f xs written second
else if bool_decide(f=strlit "increment_nonce") then nonce_with guard query after_set_for gate site xs written second
else ready_publication_with guard query after_set_for gate site xs written second.

Definition ready_gate_mutations {F}:=ready_writer_inputs_with (@mutation_from_journal F)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition ready_timed_gate_mutations {F}(lower:N):=ready_writer_inputs_with (@timed_mutation F lower)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition ready_timed_delegation_sites {F}(lower:N)(entry:state 64 F):=timed_reader_catalogs lower entry /\ready_timed_gate_mutations lower entry /\
(forall u,reached deleg_body entry(journal_root false)u ->lower<=clock u ->exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached deleg_body entry(function_body guestFn_destroy_storage)u ->lower<=clock u ->empty_transaction_storage u) /\timed_warm_registration lower entry.
Definition ready_timed_writer_sites {F}(start:state 64 F)lower:=forall prep depth entry,
reached Qz15.entry_call start preparation prep ->reached preparation prep depth_prepare depth ->
memory_globals depth=memory_globals prep ->reached depth_prepare depth deleg_body entry ->ready_timed_delegation_sites lower entry.
Lemma ready_writer_inputs_map {F}(g h:mutation_guard F)(en:state 64 F):(forall s w c,g s w c ->h s w c) ->
ready_writer_inputs_with g (fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True) en ->ready_writer_inputs_with h (fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True) en.
Proof.
intros Map Old gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
destruct(bool_decide(f=strlit "get_code"));[exact Old|].
destruct(bool_decide(f=strlit "htab_set"));[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"));[exact Old|].
destruct(account_query f);[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce")).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q & C);split;[exact Q|].
intros x X;exact(Map x written _(C x X)).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx & Ts & J & Q & C).
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
+ intros v x tab hash V H X K T;exact(Map x written _(J v x tab hash V H X K T)).
+ intros x X;exact(Map x written _(C x X)).
Qed.
(* At cut 0 the timed parts are the untimed inputs. *)
Theorem ready_timed_at_zero {F}(entry:state 64 F):ready_timed_delegation_sites 0 entry ->
reader_catalogs entry /\ready_gate_mutations entry /\
(forall u,reached deleg_body entry(journal_root false)u ->exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached deleg_body entry(function_body guestFn_destroy_storage)u ->empty_transaction_storage u) /\warm_registration entry.
Proof.
intros(R & G & J & Dt & Wm);split;[|split;[|split;[|split]]].
- intros gate g u A B C;exact(R gate g u A B(N.le_0_l _)C).
- refine(ready_writer_inputs_map _ _ entry _ G);intros s w c Old;exact(Old(N.le_0_l _)).
- intros u At;exact(J u At(N.le_0_l _)).
- intros u At;exact(Dt u At(N.le_0_l _)).
- intros site u xs b ls rt At Here Enter;exact(Wm site u xs b ls rt At Here Enter(N.le_0_l _)).
Qed.
End Qz3192.

Module Qz3193.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz87b Qz1eab Qz1dec Qz1eac Qz1ead.

Import Qz1eae Qz1eaf Qz1e00 Qz1e87 Qz1eb0 Qz1e8b Qz993 Qz377 Qz98a Qzaf.

Import Qz1e01 Qz1de3 Qz1eb1.

Import Qz1eb2 Qz49e Qz49f.
Definition prefix_accounts:=map strlit["account_exists";"get_pre_state_account"].
Example prefix_accounts_checked:forallb(fun f=>account_query f &&invariant_check pure_statement(query_check 5)(bodyof f))prefix_accounts=true.
Proof. vm_compute;reflexivity. Qed.

Theorem prefix_account_frames {F}(start parent gate x z:state 64 F) written second tab q f xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->w2n written<=w2n second ->
(tab=written \/tab=second) ->List.In f prefix_accounts ->lreach after_set_for gate q x ->calls_here q f xs ->
Qz1d0.entry_call x f xs b ls rt ->authorization_tables x written second ->
evaluate(b,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->loop_query_registration gate written second ->
authorization_tables z written second /\authorization_array_end z tab=authorization_array_end x tab.
Proof.
intros M Base Root Pre W Order Which Member At Here Ent Pair E Good Cs Arena Inputs.
pose proof(proj1(forallb_forall _ _)prefix_accounts_checked f Member)as Checks;apply andb_true_iff in Checks as(Q & Checked).
pose proof(lreach_reached _ _ _ _ At)as P.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)P))as ToX.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ ToX)Ent)as Id.
pose proof(call_lift _ _ _ _ _ _ _ _ _ P Here Ent _ _ (reached_root _ _))as V.
pose proof(query_gate_layout start parent gate _ written second f b M Base Root Cs Arena Pre W V Q Id(Inputs q f xs x b ls rt At Q Here Ent))as Layout.
rewrite <-Id in Checked.
exact(query_body_array_end _ (set_locals ls(dec_clock x)) z written second tab 5 o (path_mapped _ _ _ _ M ToX)
(eq_trans(path_base_address _ _ _ _ ToX)Base) Order Which Checked Layout
(pair_same_data x _ written second Order eq_refl eq_refl eq_refl Pair) E Good).
Qed.

Theorem prefix_code_frames {F}(gate x z:state 64 F) written second q xs b ls rt o:
mapped gate ->lreach after_set_for gate q x ->w2n written<=w2n second ->
reached_code_catalog after_set_for gate q xs written second ->authorization_tables x written second ->
Qz1d0.entry_call x(strlit "get_code")xs b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->
authorization_tables z written second /\authorization_array_end z second=authorization_array_end x second.
Proof.
intros M Path Order Catalog Pair Ent E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mx)Ent)as Id;rewrite get_code_query_body in Id;subst b.
set(call:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pair as(hp & a & d & H & A & Cap & G).
assert(Ge:instance_group call hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame x call hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
destruct(code_fixed_peers call z hp written second a d rv Mx Order H A Cap Ge(Catalog x _ ls rt Path Ent hp a d H G)E)
as(top & Pt & Al & Size & New);split;[exists top,a,d;auto|].
exact(fixed_row_end x z hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct Ent as(vs & _ & L & _);rewrite(proj1 Mx)in L;exfalso.
exact(no_dispatch_nonfee_error (strlit "get_code") ltac:(vm_compute;reflexivity) _ _ _ _ L call z err(proj1 Mx)E).
Qed.
End Qz3193.

Module Qz3194.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz87b Qz1eab Qz1dec Qz1eac Qz1ead.

Import Qz1eae Qz1eaf Qz1e00 Qz1e87 Qz1eb0 Qz1e8b Qz993 Qz377 Qz98a Qzaf.

Import Qz1e01 Qz1de3 Qz1eb1.

Import Qz1eb2 Qz1deb Qz1265 Qz1dbf Qz1283 Qzfe8 Qz1de1.

Import Qz3193.
Example valid_insert_sites:allcalls(strlit "htab_set")valid_authority_body=
[delegation_insert_args(strlit "written");delegation_insert_args(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.

Theorem prior_written_keeps_second {F}(start parent gate chosen x t:state 64 F) ev written second key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
lreach after_set_for gate valid_authority_body chosen ->w2n written+88<=w2n second ->
authorization_tables chosen written second ->authorization_array_end chosen written<=w2n key ->has_word chosen(strlit "authority")key ->
lreach valid_authority_body chosen q x ->inserts_into(strlit "set_for")q=false ->calls_here q(strlit "htab_set")xs ->
Qz1d0.entry_call x(strlit "htab_set")xs b ls rt ->authorization_tables x written second ->
evaluate(b,set_locals ls(dec_clock x))=(o,t) ->finish_or_error o ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->loop_query_registration gate written second ->
authorization_tables t written second /\authorization_array_end t second=authorization_array_end x second.
Proof.
intros M Base Root Ev EvLo EvHi Pre W S Body Order Pair Bound Kc Path Off Here Ent Rows E Good Cs Arena Inputs.
pose proof(allcalls_reach _ _ _ _ _ _ Path Here)as In;rewrite valid_insert_sites in In.
assert(Args:xs=delegation_insert_args(strlit "written")).
{ destruct In as[<-|[<-|[]]];[reflexivity|]. destruct q;try contradiction;destruct Here as[-> ->];discriminate Off. }
subst xs.
assert(Mark:inserts_into(strlit "written")q=true)by(destruct q;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(join_lexical_paths _ _ _ _ _ _ Body Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Pre))as Gate.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Full)))as C.
destruct(checked_scalar_call_argument x _ _ b ls rt _ _ _ 0%nat _ _ C Ent hs_lookup eq_refl eq_refl)as(tab & _ & Read & Tab).
change(has_word x(strlit "written")tab)in Read.
unfold has_word in Read;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 pair_local_scope))Full),W in Read;injection Read as <-.
destruct selection_shapes as(_ & _ & _ & _ & _ & _ & _ & Stable).
assert(Kx:has_word x(strlit "authority")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Stable Path);exact Kc).
pose proof(proj2(written_prefix_array_end start parent gate chosen x ev written second q key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)
Pair Bound Path Mark Cs Arena (fun site args v bd loc sh At Call Enter=>Inputs site(strlit "account_exists")args v bd loc sh
(join_lexical_paths _ _ _ _ _ _ Body At)ltac:(vm_compute;reflexivity) Call Enter)))as End.
destruct(direct_setter_peer_end start gate q _ written second M Base Gate Order W S Here x b ls rt o t Full Rows Ent E Good)
as(New & Keep).
- intros dst k T K;unfold has_word in T,Tab,K,Kx;rewrite Tab in T;rewrite Kx in K;injection T as <-;injection K as <-;exact End.
- split;[exact New|apply(Keep second(or_intror eq_refl));intro Bad;unfold has_word in Tab,Bad;rewrite Tab in Bad;injection Bad as Eq;rewrite Eq in Order;lia].
Qed.
End Qz3194.

Module Qz3195.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz87b Qz1eab Qz1dec Qz1eac Qz1ead.

Import Qz1eae Qz1eaf Qz1e00 Qz1e87 Qz1eb0 Qz1e8b Qz993 Qz377 Qz98a Qzaf.
Example account_exists_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz3194 Qz1eb2 Qz3193.
Lemma second_prefix_nonreader f:before_second_writer f=true ->fee_entry f=false ->arithmetic_reader 8 f=false ->
List.In f prefix_accounts \/f=strlit "get_code" \/f=strlit "htab_set".
Proof.
intros Write Fee No;unfold before_second_writer in Write;apply orb_true_iff in Write as[Left|Right].
- unfold before_written_writer in Left;apply existsb_exists in Left as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];first[solve[left;cbn;tauto]|solve[vm_compute in Fee,No;congruence]].
- apply existsb_exists in Right as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[solve[left;cbn;tauto]|solve[right;auto]|solve[vm_compute in No;congruence]].
Qed.
Theorem second_prefix_array_end {F}(start parent gate chosen u:state 64 F) ev written second site (key:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
lreach after_set_for gate valid_authority_body chosen ->w2n written+88<=w2n second ->
authorization_tables chosen written second ->authorization_array_end chosen written<=w2n key ->
authorization_array_end chosen second<=w2n key ->has_word chosen(strlit "authority")key ->
lreach valid_authority_body chosen site u ->inserts_into(strlit "set_for")site=true ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->loop_query_registration gate written second ->
(forall q xs,calls_here q(strlit "get_code")xs ->reached_code_catalog after_set_for gate q xs written second) ->
authorization_tables u written second /\authorization_array_end u second<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W S Suffix Order Pair BoundW Bound Kc Site Hit Cs Arena Inputs Codes.
pose proof(reached_trans _ _ _ _ _ _ Root (lreach_reached _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate (lreach_reached _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x second<=w2n key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second ltac:(lia) Data Dom Byte Rows)|].
assert(Keep:authorization_array_end y second=authorization_array_end x second).
{ apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(mapped_setter_prefix valid_authority_body chosen P (inserts_into(strlit "set_for")) pure_statement before_second_writer
Mc (fun x y _=>Same x y) _ _ (proj2 authority_setter_prefixes) site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mc)Path) E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path (Rows & End) Ent E Good.
pose proof(join_lexical_paths _ _ _ _ _ _ Suffix Path)as Full.
assert(Step:authorization_tables z written second /\authorization_array_end z second=authorization_array_end x second).
{ destruct(fee_entry f)eqn:Fee.
- exact(fee_preserves_array_end parent gate ev written second second q f xs (path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix ltac:(lia)(or_intror eq_refl)Fee x b ls rt o z Full Rows Ent E).
- destruct(arithmetic_reader 8 f)eqn:Read.
+ destruct Ent as(vs & _ & Look & _);pose proof(lreach_code _ _ _ _ (proj1 Mc)Path)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
pose proof(arithmetic_reader_sound 8 f Read _ _ _ _ Look (set_locals ls(dec_clock x)) z o C E)as Data.
split;[exact(pair_same_data x z written second ltac:(lia) Data D B Rows)|].
apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory z=memory x).
+ destruct(second_prefix_nonreader f Ok Fee Read)as[Account|[->| ->]].
* exact(prefix_account_frames start parent gate x z written second second q f xs b ls rt o M Base Root Prefix W ltac:(lia)
(or_intror eq_refl) Account Full Here Ent Rows E Good Cs Arena Inputs).
* exact(prefix_code_frames gate x z written second q xs b ls rt o (path_mapped _ _ _ _ M Gate) Full ltac:(lia)
(Codes q xs Here) Rows Ent E Good).
* exact(prior_written_keeps_second start parent gate chosen x z ev written second key q xs b ls rt o M Base Root Ev EvLo EvHi
Prefix W S Suffix Order Pair BoundW Kc Path Off Here Ent Rows E Good Cs Arena Inputs). }
split;[exact(proj1 Step)|rewrite(proj2 Step);exact End].
Qed.
End Qz3195.

Module Qz3196.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz87b Qz1eab Qz1dec Qz1eac Qz1ead.

Import Qz1eae Qz1eaf Qz1e00 Qz1e87 Qz1eb0 Qz1e8b Qz993 Qz377 Qz98a Qzaf.

Import Qz1de3 Qz1283.
Definition authorization_iteration:=match authorizations_loop with While _ body=>body|_=>Skip end.
Example before_selection_quote:
before_setter selection_boundary pure_statement(arithmetic_reader 8)authorization_iteration=true /\
selection_boundary selection_site=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem selection_seed_from_iteration {F}(en before:state 64 F) written second:
mapped en ->w2n written<=w2n second ->authorization_tables en written second ->
lreach authorization_iteration en selection_site before ->authorization_tables before written second.
Proof.
intros M Order Init Path.
refine(mapped_setter_prefix authorization_iteration en (fun v=>authorization_tables v written second)
selection_boundary pure_statement(arithmetic_reader 8) M (fun x y _=>pair_same_data x y written second Order)
_ _ (proj1 before_selection_quote) selection_site before Init Path (proj2 before_selection_quote)).
- intros q Leaf x o z P Pair E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(pair_same_data x z written second Order(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 M)P)E) D B Pair).
- intros q f xs Off Read Here x b ls rt o z P Pair (vs & Args & Look & Tick) E Flow.
pose proof(lreach_code _ _ _ _ (proj1 M)P)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(pair_same_data x z written second Order(arithmetic_reader_sound 8 f Read _ _ _ _ Look
(set_locals ls(dec_clock x)) z o C E)D B Pair).
Qed.

Example iteration_setter_scope:
inside_mark initial_authority calls_setter authorization_iteration=true /\
List.filter initial_authority(subs authorization_iteration)=[Dec(strlit "authority")One(panLang.Const(n2w 0))authority_locals].
Proof. vm_compute;split;reflexivity. Qed.

Theorem iteration_setter_origin {F}(en u:state 64 F) q args key written second:
mapped en ->w2n written<=w2n second ->authorization_tables en written second ->
lreach authorization_iteration en q u ->calls_here q(strlit "htab_set")args ->has_word u(strlit "authority")key ->
exists before chosen,lreach authorization_iteration en selection_site before /\authorization_tables before written second /\
has_word before(strlit "authority")(n2w 0) /\evaluate(selection_test,before)=(None,chosen) /\
has_word chosen(strlit "authority")key /\key<>n2w 0 /\lreach valid_authority_body chosen q u.
Proof.
intros M Order Init Path Here K.
destruct(selection_before_scoped_setter authorization_iteration en u q args key (proj1 iteration_setter_scope)(proj2 iteration_setter_scope)
Path Here K)as(before & chosen & Visit & Rest).
exists before,chosen;exact(conj Visit(conj(selection_seed_from_iteration en before written second M Order Init Visit)Rest)).
Qed.
End Qz3196.

Module Qz3197.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz87b Qz1eab Qz1dec Qz1eac Qz1ead.

Import Qz1eae Qz1eaf Qz1e00 Qz1e87 Qz1eb0 Qz1e8b Qz993 Qz377 Qz98a Qzaf.

Import Qz1e01 Qz1de3 Qz1eb1.

Import Qz1eb2 Qz1deb Qz1265 Qz1dbf Qz1283 Qzfe8 Qz1de1.

Import Qz3195.
Import Qz3196 Qz3194.
Theorem iteration_direct_order {F}(start parent gate iter u:state 64 F)ev written second site xs b ls rt tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
w2n written+88<=w2n second ->calls_here site(strlit "htab_set")xs ->
lreach after_set_for gate authorization_iteration iter ->authorization_tables iter written second ->
lreach authorization_iteration iter site u ->(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->loop_query_registration gate written second ->
(forall q args,calls_here q(strlit "get_code")args ->reached_code_catalog after_set_for gate q args written second) ->
Qz1d0.entry_call u(strlit "htab_set")xs b ls rt ->has_word(set_locals ls(dec_clock u))(strlit "t")tab ->
has_word u(strlit "authority")key ->authorization_array_end u tab<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Pre Warm W S Zero Order Here Iter Init Visit Cs Arena Queries Codes Ent Tab K.
pose proof(join_lexical_paths _ _ _ _ _ _ Iter Visit)as Path.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Iter)))as Mi.
destruct(iteration_setter_origin iter u site xs key written second Mi ltac:(lia) Init Visit Here K)
as(before & chosen & P & Seed & K0 & Test & Kc & NZ & Suffix).
destruct(valid_authority_paths _ gate before chosen key(join_lexical_paths _ _ _ _ _ _ Iter P)Test Kc NZ)as(Cond & Body).
assert(Bounds:forall local,local=written \/local=second ->
authorization_tables chosen written second /\authorization_array_end chosen local<=w2n key).
{ intros local Which;exact(registered_selected_key_bound start parent gate before chosen written second local key M Base Root Pre Warm W S Zero
Cond ltac:(lia) Which Seed K0 Test Kc NZ Cs Arena
(fun q args x bd loc sh V Call Enter=>Queries q(strlit "validate_authorization_checks")args x bd loc sh
(join_lexical_paths _ _ _ _ _ _ Cond V)ltac:(vm_compute;reflexivity) Call Enter)). }
destruct(Bounds written(or_introl eq_refl))as(Pair & Bw).
pose proof(allcalls_reach _ _ _ _ _ _ Suffix Here)as Args;rewrite valid_insert_sites in Args.
destruct Args as[<-|[<-|[]]].
- assert(Dest:inserts_into(strlit "written")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)(lreach_reached _ _ _ _ Path)))as From.
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 0%nat _ _ (path_code _ _ (proj1 M) _ _ From)Ent hs_lookup eq_refl eq_refl)
as(dst & _ & Read & Arg).
unfold has_word in Arg,Tab;rewrite Tab in Arg;injection Arg as <-.
change(has_word u(strlit "written")tab)in Read.
unfold has_word in Read;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 pair_local_scope))Path),W in Read;injection Read as <-.
exact(proj2(written_prefix_array_end start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)
Pair Bw Suffix Dest Cs Arena (fun q args x b ls rt Path Call Ent=>Queries q (strlit "account_exists") args x b ls rt
(join_lexical_paths _ _ _ _ _ _ Body Path) ltac:(vm_compute;reflexivity) Call Ent))).
- assert(Dest:inserts_into(strlit "set_for")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)(lreach_reached _ _ _ _ Path)))as From.
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 0%nat _ _ (path_code _ _ (proj1 M) _ _ From)Ent hs_lookup eq_refl eq_refl)
as(dst & _ & Read & Arg).
unfold has_word in Arg,Tab;rewrite Tab in Arg;injection Arg as <-.
change(has_word u(strlit "set_for")tab)in Read.
unfold has_word in Read;rewrite(lreach_lkeep _ _ _ _ _ (proj2(proj2 pair_local_scope))Path),S in Read;injection Read as <-.
exact(proj2(second_prefix_array_end start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W S Body Order Pair
Bw(proj2(Bounds second(or_intror eq_refl)))Kc Suffix Dest Cs Arena Queries Codes)).
Qed.
End Qz3197.

Module Qz3198.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz87b Qz1eab Qz1dec Qz1eac Qz1ead.

Import Qz1eae Qz1eaf Qz1e00 Qz1e87 Qz1eb0 Qz1e8b Qz993 Qz377 Qz98a Qzaf.

Import Qz1de3 Qz1283.
Import Qz310 Qz3196.
Definition iteration_binding(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "auth")|_=>false end.
Definition iteration_leaf(p:prog 64):=iteration_binding p ||pure_statement p.
Example iteration_traversal_checks:
invariant_check iteration_leaf(fun _=>false)after_set_for=true /\
forallb(fun p=>negb(iteration_leaf p) || forallb(fun q=>negb(auth_while q))(subs p))(subs after_set_for)=true /\
List.filter iteration_binding(subs after_set_for)=[authorization_iteration] /\
List.filter(immediate_mark iteration_binding)(subs after_set_for)=[authorizations_loop] /\
inside_mark iteration_binding pair_setter after_set_for=true /\
invariant_check pair_leaf pair_callee authorization_iteration=true /\
forallb(fun p=>negb(pair_leaf p) || forallb(fun q=>negb(pair_setter q))(subs p))(subs authorization_iteration)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma lexical_parent_mark {F} mark p(s:state 64 F) q u:
lchild p s q u ->mark q=true ->immediate_mark mark p=true.
Proof.
intros Edge M;destruct Edge;cbn[immediate_mark];try exact M;
try (apply orb_true_iff;auto;fail);destruct(negb _)in M;apply orb_true_iff;auto.
Qed.

Lemma binding_parent {F} root(start t:state 64 F) q mark parent:
mark root=false ->List.filter(immediate_mark mark)(subs root)=[parent] ->
lreach root start q t ->mark q=true ->exists s,lreach root start parent s /\lchild parent s q t.
Proof.
intros Off Only At M;inversion At as[|p s x v P Edge];subst;[congruence|].
assert(In:List.In p(List.filter(immediate_mark mark)(subs root)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ P)|exact(lexical_parent_mark _ _ _ _ _ Edge M)]).
rewrite Only in In;destruct In as[<-|[]];eauto.
Qed.

Theorem iteration_entry_pair {F}(gate iter:state 64 F)written second:
mapped gate ->w2n written<=w2n second ->authorization_tables gate written second ->
(forall x,lreach after_set_for gate authorization_iteration x ->
forall r t,authorization_tables x written second ->evaluate(authorization_iteration,x)=(r,t) ->
launch_flow r ->authorization_tables t written second) ->
lreach after_set_for gate authorization_iteration iter ->authorization_tables iter written second.
Proof.
intros M Order Init Complete Path.
destruct iteration_traversal_checks as(Check & Scope & Only & Parent & _).
assert(On:iteration_binding authorization_iteration=true)by(vm_compute;reflexivity).
destruct(binding_parent after_set_for gate iter _ iteration_binding _ ltac:(vm_compute;reflexivity) Parent Path On)as(h & Visit & Edge).
pose(P:=fun x:state 64 F=>authorization_tables x written second).
assert(Head:P h).
{ refine(observed_marked_heap after_set_for gate P (fun x y=>pair_same_data x y written second Order)
iteration_leaf auth_while (fun _=>false) authorizations_loop h M Check Scope _ _ Init Visit ltac:(vm_compute;reflexivity)).
- intros p Leaf x r t R Live E Flow;apply orb_true_iff in Leaf as[Bind|Pure].
+ assert(In:List.In p(List.filter iteration_binding(subs after_set_for)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ R)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]];exact(Complete x R r t Live E Flow).
+ destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(pair_same_data x t written second Order(arithmetic_read_only_sound no_reads no_reads_sound p Pure x t r
(lreach_code _ _ _ _ (proj1 M)R)E)D B Live).
- intros p f args Bad;discriminate. }
assert(FromWhile:forall p(x:state 64 F)q y,lchild p x q y ->auth_while p=true ->auth_while q=false ->y=dec_clock x).
{ intros p x q y E;destruct E;cbn[auth_while];intros;congruence. }
pose proof(FromWhile _ _ _ _ Edge eq_refl eq_refl)as Step.
subst iter;exact(pair_same_data h _ written second Order eq_refl eq_refl eq_refl Head).
Qed.
End Qz3198.

Module Qz3199.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import words.
Import Qz1e2d Qz1e8a Qz1e2f Qz1e2e Qz5d6 Qz5d4 Qz1e8f Qz1e8e Qz1eaa Qz1ea7 Qz1ea1 Qz1ca0 Qz7f2 Qz190f Qzd6c Qz1d1 Qz10e2 Qz197 Qzd12 Qz1033 Qzd13 Qz1b8 Qz1e2 Qz9a8 Qz143a Qzd5 Qz8a Qzb0 Qz1e7f Qz9a7 Qze83 Qzf20 Qzd8d Qz89e Qzd7b Qz9cd Qz2be Qzf12 Qzc4 Qz1bd Qz848 Qzd7f Qzdfe Qzc45 Qz1901 Qzd7d Qz1518 Qz176f Qz1210 Qz1e5d Qz1e83 Qz1e84 Qz9af Qz9b0 Qza01 Qz84f Qz1e88 Qz1e89 Qz1e7d Qz17aa Qz1eb6 Qz1eb4 Qz1773 Qzd77 Qzd80 Qzd81 Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26 Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7 Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c Qz1de0 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9 Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974 Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75 Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432 Qz87b Qz1eab Qz1dec Qz1eac Qz1ead Qz1eae Qz1eaf Qz1e00 Qz1e87 Qz1eb0 Qz1e8b Qz993 Qz377 Qz98a Qzaf Qz1e01 Qz1de3 Qz1eb1 Qz1eb2 Qz1deb Qz1265 Qz1dbf Qz1283 Qzfe8 Qz1de1 Qz3195 Qz3196 Qz3194 Qz3197 Qz3198 Qz1e7b Qz1e7a Qz1eb3 Qz1eb5 Qz1eb7 Qz3190 Qz3191 Qz3192 Qza14 Qz1029 Qz12dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* The route from the writer inputs of set_delegation to the loop carry, for the
   ready form of the publication claim.  Each statement is the one of
   AuthorizationWarmWriter, AuthorizationPhysicalWriters,
   AuthorizationGateReaders, AuthorizationLoopCarry or ReceiptWriterExit with
   that claim replaced. *)
Local Opaque arithmetic_reader arithmetic_read_only invariant_check.
Definition ready_authorization_writer_inputs {F}:=ready_writer_inputs_with (@direct_mutation F)(@reached_code_catalog F)(@registered_query_body F).
Definition ready_physical_writer_inputs {F}:=ready_writer_inputs_with (@mutation_from_journal F) (@lookup_row_inputs F)(@query_row_inputs F).
Lemma ready_gate_query_registration {F}(en gate:state 64 F) written second:
ready_authorization_writer_inputs en ->lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->loop_query_registration gate written second.
Proof.
intros Inputs Pre Order W S site f xs u b ls rt Path Q Here Ent.
unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
destruct K as[<-|[<-|[<-|[<-|[]]]]].
4:{ pose proof(allcalls_reach _ _ _ _ _ _ Path Here)as Bad;rewrite no_loop_get_account in Bad;contradiction. }
all:lazymatch type of Here with calls_here _ ?f _=>
pose proof(Inputs gate written second Pre Order W S site f xs ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) Here ltac:(discriminate))as Source;
change(reached_account_query_layouts after_set_for gate site f xs written second)in Source;
exact(Source u b ls rt Path Ent)end.
Qed.
Theorem ready_warm_pair_writers {F}(start en:state 64 F) ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body en ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->(forall key,List.In key root_constants ->global_word start key) ->(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->warm_registration en ->ready_authorization_writer_inputs en ->
forall gate written second,lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
forall site f xs,authorization_writer f=true ->fee_entry f=false ->calls_here site f xs ->
f<>strlit "htab_set" ->preserves_lexical_invocation after_set_for gate (fun t=>authorization_tables t written second)site f xs.
Proof.
intros ActiveEv EvLo EvHi Ms Base Root Zero Constants Arena Rows Sources gate written second Prefix Order W S site f xs Writer Fee Here OtherSetter.
specialize(Sources gate written second Prefix Order W S site f xs Writer Fee Here).
destruct(classic(f=strlit "warm_address"))as[->|Other].
2: { specialize(Sources Other);destruct(bool_decide(f=strlit "get_code"))eqn:Code.
2: { destruct(bool_decide(f=strlit "htab_set"))eqn:Setter.
2: { destruct(bool_decide(f=strlit "recover_authority"))eqn:Recovery.
2:{ destruct(account_query f)eqn:Q.
2:{ destruct(bool_decide(f=strlit "increment_nonce"))eqn:N.
2:{ pose proof(remaining_writer_name f Writer Fee Q Other Code Setter Recovery N)as ->.
intros u b ls rt r t Path Pair Ent Run Good.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Prefix) ToB))as Full.
destruct(Sources u b ls rt Path Ent)as(tx & Ts & Pub & Get & Commit).
destruct(delegation_set_code_entry en u site xs b ls rt (path_code _ _ (proj1 Ms) _ _ Root)
(reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Prefix)(lreach_reached _ _ _ _ Path)) Here Ent)
as(-> & ptr & n & Ptr & Len & _).
refine(ready_set_code_preserves_pair start _ t written second tx ptr n r Ms Base Full
(written_above_sponge start en gate written Ms Base Root Prefix W)ltac:(lia) Ts Ptr Len Pub _ Commit
(pair_same_data u _ written second ltac:(lia) eq_refl eq_refl eq_refl Pair) Run Good).
intros x V;exact(query_gate_layout start en gate x written second (strlit "get_account") _ Ms Base Root Constants Arena Prefix W
(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (Get _ V)). }
apply bool_decide_spec in N;subst f;intros u b ls rt r t Path Pair Ent Run Good.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as At.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ At ToB)as Full.
destruct(Sources u b ls rt Path Ent)as(Get & Commit).
pose proof(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Path) Ent)as Id.
change(b=function_body guestFn_increment_nonce)in Id;subst b.
refine(nonce_preserves_pair _ t written second r (path_mapped _ _ _ _ Ms Full)(eq_trans(path_base_address _ _ _ _ Full)Base)
ltac:(lia) (pair_same_data u _ written second ltac:(lia) eq_refl eq_refl eq_refl Pair) _ Commit Run Good).
intros x V;exact(query_gate_layout start en gate x written second (strlit "get_account") _ Ms Base Root Constants Arena Prefix W
(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (Get _ V)). }
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as At.
intros u b ls rt r t Path Pair Ent Run Good.
refine(checked_query_pair _ gate written second 5 (path_mapped _ _ _ _ Ms At)
(eq_trans(path_base_address _ _ _ _ At)Base)ltac:(lia)
f site xs u b ls rt r t (checked_account_query f Q)(lreach_reached _ _ _ _ Path)
Here Ent _ Pair Run Good).
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _))as ToB.
exact(query_gate_layout start en gate _ written second f b Ms Base Root Constants Arena Prefix W ToB Q
(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Path) Ent)
(Sources u b ls rt Path Ent)). }
apply bool_decide_spec in Recovery;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as At.
exact(recovery_pair_invocation _ gate site xs written second (path_mapped _ _ _ _ Ms At)
(eq_trans(path_base_address _ _ _ _ At)Base)ltac:(lia) (recovery_cells_at_gate start en gate site xs written second Ms Base Root Prefix W Zero Here)). }
apply bool_decide_spec in Setter;contradiction. }
apply bool_decide_spec in Code;subst f.
exact(code_pair_invocation after_set_for gate site xs written second
(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix)))ltac:(lia) Sources). }
intros u b ls rt r t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ Ms Root)as M.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path)))as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Enter)as Id.
unfold bodyof in Id;rewrite warm_address_lookup in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
destruct Pair as(hp & a & d & H & A & Cap & Group).
destruct(Rows site u xs _ ls rt (lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path)) Here Enter)
as(h & child & warm & Heap & Limit & Ev & Slot & Ready & AwayRows).
assert(Eq:h=hp)by(change(heap_ptr_at u h)in Heap;unfold heap_ptr_at in H,Heap;rewrite H in Heap;now injection Heap).
subst h.
pose proof(AwayRows gate written second a d Prefix Path W S Group)as Peers.
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame u e hp hp _ _ Group ltac:(lia) eq_refl eq_refl);reflexivity. }
exact(warm_peer_frame e t child warm hp written second a d r Mu Ev Slot Ready H A Cap Ge Peers Run Good).
Qed.
Local Opaque bodyof.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem ready_physical_writer_inputs_sound input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->ready_physical_writer_inputs en ->ready_authorization_writer_inputs en.
Proof.
intros D start Root Raw gate written second Prefix Order W S site f xs Writer Fee Here Other.
specialize(Raw gate written second Prefix Order W S site f xs Writer Fee Here Other).
assert(Query:forall b e,reached after_set_for gate b e ->query_row_inputs b e written second ->registered_query_body b e written second).
{ intros b e Visit (Setters & Codes);split;[exact Setters|].
intros v hp a d Code H Pair;exact(initialized_code_rows input ctxt s0 k en gate written second _ v a d D Root Prefix W
(reached_trans _ _ _ _ _ _ Visit Code)(Codes _ _ _ _ Code H Pair)). }
assert(Into:forall u b ls rt,lreach after_set_for gate site u ->Qz1d0.entry_call u f xs b ls rt ->
reached after_set_for gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _)). }
assert(Journal:forall p x,reached after_set_for gate p x ->initialized_journal_at x written).
{ intros p x At log J;exact(initialized_mutation_journal start en gate x written p log
(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D))
(Qz45f.declaration_base _ _ _ D) Root Prefix W At J). }
cbv beta iota zeta delta [ready_physical_writer_inputs ready_authorization_writer_inputs ready_writer_inputs_with] in Raw |- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
exact(initialized_code_rows input ctxt s0 k en gate written second _ _ a d D Root Prefix W (Into _ _ _ _ Path Ent)
(Raw u b ls rt Path Ent hp a d H Pair)).
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+ intros u b ls rt Path Ent;exact(Query _ _ (Into _ _ _ _ Path Ent)(Raw _ _ _ _ Path Ent)).
+ destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
* apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Raw _ _ _ _ Path Ent)as(Get & Commit);split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _ (reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
* pose proof(remaining_writer_name f Writer Fee Account Other Code)as Last.
specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Raw _ _ _ _ Path Ent)as(tx & Ts & Pub & Get & Commit).
exists tx;split;[exact Ts|split].
{ intros v x tab hash V Hash X Key Slot;apply(Pub v x tab hash V Hash X Key Slot);eapply Journal.
exact(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)(reached_trans _ _ _ _ _ _ V X)). }
split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _ (reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
Qed.
Theorem ready_gate_reader_writers input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->gate_reader_inputs en ->ready_gate_mutations en ->ready_physical_writer_inputs en.
Proof.
intros D start Root Reads Mut gate written second Pre Order W S site f xs Writer Fee Here Other.
destruct(Reads gate written second Pre Order W S)as(Accounts & Codes).
specialize(Mut gate written second Pre Order W S site f xs Writer Fee Here Other).
assert(Into:forall u b ls rt,lreach after_set_for gate site u ->Qz1d0.entry_call u f xs b ls rt ->
reached after_set_for gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _)). }
assert(Query:forall name e,account_query name=true ->reached after_set_for gate(bodyof name)e ->
query_row_inputs(bodyof name)e written second).
{ intros name e Ok At;apply(reader_inputs_supply_query input ctxt s0 k en gate written second name e D Root Pre W ltac:(lia) At Ok);split.
- intros g u I Path;exact(Accounts g u I (reached_trans _ _ _ _ _ _ At Path)).
- intros u hp a d Path;exact(Codes u hp a d (reached_trans _ _ _ _ _ _ At Path)). }
assert(C:code gate=guest_table)by exact(path_code Qz15.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Root (lreach_reached _ _ _ _ Pre))).
cbv beta iota zeta delta [ready_gate_mutations ready_physical_writer_inputs ready_writer_inputs_with] in Mut |- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
pose proof(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ C Path)Ent)as Id;change(b=getcode)in Id;subst b.
apply(Codes _ hp a d (Into _ _ _ _ Path Ent) H).
apply(group_data_frame u _ hp hp _ _ Pair (N.le_refl _) eq_refl eq_refl);reflexivity.
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+ intros u b ls rt Path Ent;pose proof(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ C Path)Ent)as ->.
exact(Query f _ Account (Into _ _ _ _ Path Ent)).
+ destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
* apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Mut _ _ _ _ Path Ent)as(_ & Commit);split;[|exact Commit].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At)).
* pose proof(remaining_writer_name f Writer Fee Account Other Code)as Last;specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Mut _ _ _ _ Path Ent)as(tx & Ts & Pub & _ & Commit).
exists tx;split;[exact Ts|split;[exact Pub|split;[|exact Commit]]].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At)).
Qed.
Theorem ready_loop_setter_facts {F}(start en:state 64 F) ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body en ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->
warm_registration en ->ready_authorization_writer_inputs en ->
forall gate written second site s xs,
lreach deleg_body en after_set_for gate ->lreach after_set_for gate site s ->
pair_setter site=true ->calls_here site(strlit "htab_set")xs ->
w2n written+88<=w2n second ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
authorization_tables gate written second ->authorization_tables s written second /\
forall b ls rt tab key,Qz1d0.entry_call s(strlit "htab_set")xs b ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "t")tab ->has_word s(strlit "authority")key ->
authorization_array_end s tab<=w2n key.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose(P:=fun x:state 64 F=>authorization_tables x written second).
assert(Codes:forall q args,calls_here q(strlit "get_code")args ->reached_code_catalog after_set_for gate q args written second).
{ intros q args Call;exact(Inputs gate written second Prefix Order W S q (strlit "get_code") args
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Call ltac:(discriminate)). }
pose proof(ready_gate_query_registration en gate written second Inputs Prefix Order W S)as Queries.
assert(Rules:forall iter,lreach after_set_for gate authorization_iteration iter ->P iter ->
(forall p,pair_leaf p=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase authorization_iteration iter P p) /\
(forall p f args,pair_callee f=true ->calls_here p f args ->preserves_lexical_invocation authorization_iteration iter P p f args)).
{ intros iter Iter Initial.
refine(pair_phrase_rules start iter authorization_iteration written second M
(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Iter))ltac:(lia) _).
intros q f args Write Call u b ls rt r t LocalPath Pair Ent Run Good.
pose proof(join_lexical_paths _ _ _ _ _ _ Iter LocalPath)as Full.
destruct(classic(f=strlit "htab_set"))as[->|Other].
- exact(proj1(direct_setter_peer_end start gate q args written second M Base Gate Order W S Call
u b ls rt r t Full Pair Ent Run Good (fun tab key=>iteration_direct_order start en gate iter u ev written second q args b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Call Iter Initial LocalPath Cs Arena Queries Codes Ent))).
- destruct(fee_entry f)eqn:Fee.
+ exact(proj1(fee_preserves_array_end en gate ev written second written q f args(path_mapped _ _ _ _ M Root)Ev Low Room Prefix
ltac:(lia)(or_introl eq_refl) Fee u b ls rt r t Full Pair Ent Run)).
+ exact(ready_warm_pair_writers start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second Prefix Order W S
q f args Write Fee Call Other u b ls rt r t Full Pair Ent Run Good). }
destruct iteration_traversal_checks as(_ & _ & Only & _ & Inside & Check & Scope).
assert(Each:forall iter,lreach after_set_for gate authorization_iteration iter ->P iter).
{ intros iter Visit;apply(iteration_entry_pair gate iter written second Mg ltac:(lia) Init);[|exact Visit].
intros x At r t Initial Run Flow;destruct(Rules x At Initial)as(Leaves & Calls).
exact(mapped_lexical_check authorization_iteration x P pair_leaf pair_callee
(path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ At))
(fun x y _=>pair_same_data x y written second ltac:(lia)) Leaves Calls Check r t Initial Run Flow). }
destruct(lexical_enclosing_site iteration_binding pair_setter after_set_for gate s site Inside Path Mark)
as(body & iter & Bind & Visit & LocalPath).
assert(In:List.In body(List.filter iteration_binding(subs after_set_for)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]].
pose proof(Each iter Visit)as Initial;destruct(Rules iter Visit Initial)as(Leaves & Calls).
split.
2:{ intros b ls rt tab key Ent T K;exact(iteration_direct_order start en gate iter s ev written second site xs b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Here Visit Initial LocalPath Cs Arena Queries Codes Ent T K). }
exact(observed_marked_heap authorization_iteration iter P (fun x y=>pair_same_data x y written second ltac:(lia))
pair_leaf pair_setter pair_callee site s (path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ Visit))
Check Scope Leaves Calls Initial LocalPath Mark).
Qed.
Theorem ready_loop_pair_carry {F}(start en:state 64 F) ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body en ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->
warm_registration en ->ready_authorization_writer_inputs en ->local_pair_carry en.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
exact(proj1(ready_loop_setter_facts start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs
gate written second site s xs Prefix Path Mark Here Order W S Init)).
Qed.
Lemma ready_writer_clock {F} root (start:state 64 F) lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(reached_return_time _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn [snd] in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
Lemma ready_writers_above_exit {F}(en:state 64 F) lower:
lower<=clock(snd(evaluate(deleg_body,en))) ->
ready_timed_delegation_sites lower en ->ready_timed_delegation_sites 0 en.
Proof.
intros End (R & Old & J0 & Dt & Wm).
pose proof(ready_writer_clock _ _ _ End)as Time.
split;[|split;[|split;[|split]]].
- intros gate g u A B _ C.
exact(R gate g u A B (Time _ _ (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ A) B)) C).
- unfold ready_timed_gate_mutations in *.
intros gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
pose proof(lreach_reached _ _ _ _ Gate)as G.
destruct(bool_decide(f=strlit "get_code"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "htab_set"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:?;[exact Old|].
destruct(account_query f)eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nc.
+ intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q & C);split;[exact Q|].
pose proof(reached_trans _ _ _ _ _ _ G(lreach_reached _ _ _ _ At))as Site.
assert(Fun:f=strlit "increment_nonce")by (apply bool_decide_spec in Nc;exact Nc).
rewrite Fun in Here.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
intros x X _;exact(C x X(Time _ _ (reached_trans _ _ _ _ _ _ Run X))).
+ intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx & Ts & J & Q & C).
pose proof(reached_trans _ _ _ _ _ _ G(lreach_reached _ _ _ _ At))as Site.
assert(Fun:f=strlit "set_code")by (eapply remaining_writer_name;eassumption).
rewrite Fun in Here.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
* intros v x tab hash V H X K T _;exact(J v x tab hash V H X K T
(Time _ _ (reached_trans _ _ _ _ _ _ Run(reached_trans _ _ _ _ _ _ V X)))).
* intros x X _;exact(C x X(Time _ _ (reached_trans _ _ _ _ _ _ Run X))).
- intros u At _;exact(J0 u At(Time _ _ At)).
- intros u At _;exact(Dt u At(Time _ _ At)).
- intros site u xs b ls rt At Here Enter e _.
exact(Wm site u xs b ls rt At Here Enter(Time _ _ (entry_reached _ _ _ _ _ _ _ _ _ At Here Enter))).
Qed.
End Qz3199.

Module Qz319a.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz785 Qz489 Qz5cd Qz343 Qz1d0 Qz1dd Qz30f Qz487 Qza1 Qzf Qz1029 Qzbf Qz483 Qz488.


Open Scope N_scope.
Import Qz1248 Qz1e Qz2ef Qz1e3 Qze0d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf43 Qz489 Qz785 Qza1 Qz2ef Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3.
Open Scope N_scope.

Import Qz18d7 Qz78f Qz505 Qza2 Qzf Qzd Qza14 Qz487 Qz483 Qz12dc Qze0d Qz1e2.

Import Qz1974 Qz18eb Qz1029 Qz785 Qza0 Qza1.
Local Opaque evaluate guest_table guestAst.
(* Where an invariant stands at a reached state.  The earlier checks carry an
   invariant through a completed phrase; these carry it to any state reached
   inside, with the clock taken at that state. *)
Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->launch_flow o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->calls_here a f xs ->Qz1d0.entry_call u f xs b ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->finish_or_error o ->cut<=clock t ->P call ->P t.

Lemma lexical_done p s o t:invariant_check phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->launch_flow o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Ms.
refine(mapped_lexical_check p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(reached_return_time _ _ _ _(lreach_reached _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(join_lexical_paths _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lex)Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(join_lexical_paths _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia)
(Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p (s:state 64 F) q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;
repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
Definition in_phrase q u:=exists a v,phrase a=true /\lreach root en a v /\cut<=clock v /\P v /\reached a v q u.
Definition in_callee q u:=exists a v f xs b ls rt,callee f=true /\lreach root en a v /\calls_here a f xs /\
Qz1d0.entry_call v f xs b ls rt /\let call:=set_locals ls(dec_clock v)in cut<=clock call /\P call /\reached b call q u.
Theorem lexical_site q u:invariant_check phrase callee root=true ->P en ->reached root en q u ->cut<=clock u ->
(lreach root en q u /\invariant_check phrase callee q=true /\P u) \/in_phrase q u \/in_callee q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Edge];intro Cut;[left;split;[apply lr0|auto]|].
pose proof(child_clock _ _ _ _ Edge)as Le.
destruct(IH ltac:(lia))as[(Lex & Ok & Ps)|[(a & v & Hit & Lex & Cv & Pv & In)|(a & v & f & xs & b & ls & rt & Hit & Lex & Here & Enter & Cv & Pv & In)]].
2:{ right;left;exists a,v;split;[exact Hit|split;[exact Lex|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]. }
2:{ right;right;exists a,v,f,xs,b,ls,rt;split;[exact Hit|split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]]]. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(phrase p)eqn:Hit.
{ right;left;exists p,s;split;[exact Hit|split;[exact Lex|split;[lia|split;[exact Ps|exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge)]]]]. }
destruct(child_cases _ _ _ _ Edge)as[Step|(f & xs & ls & rt & Here & Enter & ->)].
2:{ right;right;exists p,s,f,xs,q,ls,rt;split.
- destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[invariant_check]in Ok;rewrite Hit in Ok.
+ lazymatch type of Ok with(match ?k with _=>_ end)=true=>destruct k as[[dst[h|]]|]end;try discriminate;apply andb_true_iff in Ok;exact(proj2 Ok).
+ apply andb_true_iff in Ok;exact(proj1 Ok).
- split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cut|split;[exact(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)|apply reached_root]]]]]. }
left;split;[exact(lrs _ _ _ _ _ _ Lex Step)|].
pose proof Step as Step0;destruct Step;cbn[invariant_check]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[invariant_check];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(entry_reached _ _ _ _ f args _ _ _ At(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(mapped_preserved _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
End Qz319a.

Module Qz319b.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz785 Qz489 Qz5cd Qz343 Qz1d0 Qz1dd Qz30f Qz487 Qza1 Qzf Qz1029 Qzbf Qz483 Qz488.


Open Scope N_scope.
Import Qz1248 Qz1e Qz2ef Qz1e3 Qze0d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf43 Qz489 Qz785 Qza1 Qz2ef Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3.
Open Scope N_scope.

Import Qz18d7 Qz78f Qz505 Qza2 Qzf Qzd Qza14 Qz487 Qz483 Qz12dc Qze0d Qz1e2.

Import Qz1974 Qz18eb Qz1029 Qz785 Qza0 Qza1.
Local Opaque evaluate guest_table guestAst.
Import Qz319a.
Local Opaque evaluate guest_table guestAst.
Import Qz1c42.
Local Opaque evaluate guest_table guestAst.
(* What a state reached inside a phrase looks like, one constructor at a time. *)
Lemma inside_seq {F} p q (s:state 64 F) r u:reached(Seq p q)s r u ->
r=Seq p q \/reached p s r u \/exists m,evaluate(p,s)=(None,m) /\reached q m r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;[right;left;exact In|right;right;eexists;split;eassumption].
Qed.
Lemma inside_if {F} g p q (s:state 64 F) r u:reached(If g p q)s r u ->
r=If g p q \/exists w,eval s g=Some(ValWord w) /\((w<>n2w 0 /\reached p s r u) \/(w=n2w 0 /\reached q s r u)).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in In;[apply bool_decide_spec in Z;right;auto|].
left;split;[intro E;subst w;vm_compute in Z;discriminate Z|exact In].
Qed.
Lemma inside_dec {F} x sh e p (s:state 64 F) r u:reached(Dec x sh e p)s r u ->
r=Dec x sh e p \/exists val,eval s e=Some val /\sh=shape_of val /\reached p(set_var x val s)r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|auto].
Qed.
Lemma inside_bind {F} key sh f args tail (s:state 64 F) r u:reached(DecCall key sh f args tail)s r u ->
r=DecCall key sh f args tail \/exists b ls rt,Qz1d0.entry_call s f args b ls rt /\
(reached b(set_locals ls(dec_clock s))r u \/exists val z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\shape_of val=rt /\reached tail(set_var key val(set_locals(locals s)z))r u).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;do 3 eexists;(split;[eassumption|]);[left;exact In|right;do 2 eexists;repeat split;try eassumption].
Qed.
Lemma inside_call {F} dst f args (s:state 64 F) r u:reached(Call(Some(dst,None))f args)s r u ->
r=Call(Some(dst,None))f args \/exists b ls rt,Qz1d0.entry_call s f args b ls rt /\reached b(set_locals ls(dec_clock s))r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;do 3 eexists;split;eassumption.
Qed.
Lemma inside_assign {F} k x e (s:state 64 F) r u:reached(Assign k x e)s r u ->r=Assign k x e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
Lemma inside_skip {F} (s:state 64 F) r u:reached Skip s r u ->r=Skip.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
Lemma inside_return {F} e (s:state 64 F) r u:reached(panLang.Return e)s r u ->r=panLang.Return e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
End Qz319b.

Module Qz319c.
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
Import SourceSemantics Parameters.
Import Qzc4 Qz1bd Qz19f Qz829 Qz99 Qzb0 Qz96 Qza1 Qz505 Qz163 Qz827 Qz197 Qzb Qz12c Qz1dd8 Qz1dd7 Qz1dcd Qz1dc3 Qz1dc5 Qz85c Qzfe8 SiteEm Qz1029 Qz125c Qz1d0 Qz30f Qz1dd Qz15 Qz1e Qzd Qzf Qz2ef Qz1700 Qz1038 Qz319b Qzd85 Qz1eee Qz1265 Qz12dc Qz248 Qz1dcc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* With an empty transaction storage table destroy_storage returns right after
   its lookup, so no write to a table is reached inside it. *)
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Definition destroy_write(q:prog 64):bool:=destruction_mark_setter q ||
(bool_decide(List.length(ep_subs q)=List.length(ep_subs(journal_root true))) &&bool_decide(ep_callees q=ep_callees(journal_root true))).
Definition destroy_lookup:=match destroy with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_after:=match destroy_lookup with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_guard:=match destroy_after with Seq p _=>p|_=>panLang.Skip end.
Definition destroy_rest:=match destroy_after with Seq _ p=>p|_=>panLang.Skip end.
Definition lookup_members:=Eval vm_compute in Nat.iter 14(fun l=>List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(ep_bodyof f))l))[strlit "htab_get"].
Definition in_lookup(f:funname):bool:=existsb(fun g=>bool_decide(f=g))lookup_members.
Lemma lookup_excludes:forallb(excluded_entry destroy_write in_lookup)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_shape:destroy=Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]))destroy_lookup.
Proof. reflexivity. Qed.
Example lookup_shape:destroy_lookup=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]destroy_after.
Proof. reflexivity. Qed.
Example after_shape:destroy_after=Seq destroy_guard destroy_rest.
Proof. reflexivity. Qed.
Example guard_shape:destroy_guard=If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Proof. reflexivity. Qed.
Example destroy_plain:forallb(fun q=>negb(destroy_write q))[destroy;destroy_lookup;destroy_after;destroy_guard;panLang.Return(panLang.Const(n2w 0));panLang.Skip]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_returns {F}(s m:state 64 F):FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)=(None,m) ->False.
Proof.
intros Miss Run;rewrite guard_shape in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite Miss in Run.

change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(@None(panSem.result 64),m))in Run;discriminate Run.
Qed.
Theorem empty_destroy_quiet {F}(s:state 64 F)q u:mapped s ->empty_transaction_storage s ->reached destroy s q u ->destroy_write q=true ->False.
Proof.
intros M(ts & tab & Ts & (Dom & Stored) & Empty)At Want.
pose proof destroy_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1 & P2 & P3 & P4 & P5 & P6 & _).
rewrite destroy_shape in At;destruct(inside_dec _ _ _ _ _ _ _ At)as[Eq|(v & LoadedValue & _ & In)].
{ rewrite<-destroy_shape in Eq;rewrite Eq in Want;rewrite Want in P1;discriminate P1. }
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One (ts+(n2w 32+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold gas_cell in Stored;rewrite Stored in LoadedValue;injection LoadedValue as <-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in *.
rewrite lookup_shape in In;destruct(inside_bind _ _ _ _ _ _ _ _ In)as[Eq|(pc & ls & rt & Enter & In1)].
{ rewrite<-lookup_shape in Eq;rewrite Eq in Want;rewrite Want in P2;discriminate P2. }
assert(C:panSem.code entry=guest_table)by exact(proj1 M).
destruct In1 as[In1|(old & z & Get & _ & _ & In1)].
{ pose proof(excluded_reach destroy_write in_lookup lookup_excludes pc(set_locals ls(dec_clock entry))q u C
(excluded_body destroy_write in_lookup lookup_excludes entry(strlit "htab_get")_ pc ls rt C Enter ltac:(vm_compute;reflexivity))In1)as Y;rewrite Want in Y;discriminate Y. }
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument entry(strlit "htab_get")_ pc ls rt _ _ _ 0%nat(strlit "t")(Var Local(strlit "outer"))C Enter Fn eq_refl eq_refl)as(w0 & -> & V0 & K0).
destruct(checked_scalar_call_argument entry(strlit "htab_get")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))C Enter Fn eq_refl eq_refl)as(w1 & _ & _ & K1).
assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply bind_same).
rewrite T in V0;injection V0 as <-.
pose proof(empty_get_returns_value(set_locals ls(dec_clock entry))z tab(ValWord w1)old C K1 K0 Empty Get)as ->.
set(cont:=set_var(strlit "m")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals entry)z))in *.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite after_shape in In1;destruct(inside_seq _ _ _ _ _ In1)as[Eq|[In2|(m & Run & _)]].
- rewrite<-after_shape in Eq;rewrite Eq in Want;rewrite Want in P3;discriminate P3.
- rewrite guard_shape in In2;destruct(inside_if _ _ _ _ _ _ In2)as[Eq|(w & _ & [(_ & In3)|(_ & In3)])].
+ rewrite<-guard_shape in Eq;rewrite Eq in Want;rewrite Want in P4;discriminate P4.
+ rewrite(inside_return _ _ _ _ In3)in Want;rewrite Want in P5;discriminate P5.
+ rewrite(inside_skip _ _ _ In3)in Want;rewrite Want in P6;discriminate P6.
- exact(guard_returns _ _ Miss Run).
Qed.
Example delete_is_a_write:destroy_write(journal_root true)=true.
Proof. vm_compute;reflexivity. Qed.
(* The two consumers of the old registered_destroy_entry. *)
Theorem empty_destroy_no_delete {F}(s u:state 64 F):mapped s ->empty_transaction_storage s ->reached destroy s(journal_root true)u ->False.
Proof. intros M E At;exact(empty_destroy_quiet s _ u M E At delete_is_a_write). Qed.
Theorem empty_destroy_no_mark {F}(s u:state 64 F)site:mapped s ->empty_transaction_storage s ->reached destroy s site u ->destruction_mark_setter site=true ->False.
Proof. intros M E At K;refine(empty_destroy_quiet s site u M E At _);unfold destroy_write;rewrite K;reflexivity. Qed.
End Qz319c.

Module Qz319d.
Import Qz3192 Qz3199.
Import Qzd85 Qz319c.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1eb5 Qz1e0a Qz1eb3 Qz1de7 Qz1de6 Qz1ebe Qz1de1 Qz1dc9 Qz1eee Qzc4 Qz1eed Qz1ebf Qz1e81 Qz1dda Qz1dde Qz1ddd Qz1dd9 Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz1d0 Qz30f Qz1dd Qz15 Qzf20 Qzd6c Qz1e Qzd Qzf Qz1e3 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1ef1.
Import Qz1ef2.
Definition empty_authorization_source_rows {F}(en:state 64 F):=
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->empty_transaction_storage writer) /\
warm_registration en /\ready_physical_writer_inputs en /\
(external_setter_rows en (fun _=>True) \/
code_mark_registration en /\external_setter_rows en (fun x=>x<>gas_load(strlit "ts")40)).

Import SourceSemantics Parameters.
Import Qz7a6 Qz45f Qz26 Qz993 Qz98a Qzaf.
Theorem empty_authorization_source_rows_sound input ctxt s0 k en ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->authorization_recipient_seed en ->empty_authorization_source_rows en ->authorization_table_inputs en.
Proof.
intros D start Root Active Low Room Arena Seed (Journal & Destroy & Warm & Nonfee & Insert);assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D));pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(initialized_recipient_key input ctxt s0 k en D Root Seed)as Keys.
pose proof(ready_loop_pair_carry start en ev Active Low Room M (declaration_base _ _ _ D) Root
(declared_workspace_zero _ _ D)(Qz993.installed_root_constants _ _ _ _ D) Arena Warm (ready_physical_writer_inputs_sound input ctxt s0 k en D Root Nonfee))as Carry;split.
- intros del u At;destruct del.
+ destruct(delegated_destroy_origin en u (proj1 Me)At)as(writer & Prior & Path).
exfalso;exact(empty_destroy_no_delete writer u (path_mapped _ _ _ _ Me Prior)(Destroy writer Prior) Path).
+ destruct(Journal u At)as(bs & tx & msg & fence & first & owns & log & Rows & Own & G).
exact(delegated_jset_layout en u bs tx msg fence first owns log(proj1 Me)At Rows Own G).
- intros site s xs b ls rt Visit H Fw S R Enter.
destruct(classic(exists k v,xs=[gas_load(strlit "ev")168;k;v]))as[(k1 & v & ->)|Cold].
{ exact(registered_warm_setter start en s site k1 v b ls rt M Root Warm Visit H Enter). }
destruct(classic(exists key value,xs=[gas_load(strlit "ts")40;key;value]))as[CodeMark|NoCode].
{ destruct CodeMark as(key & value & ->);destruct Insert as[Legacy|(Rows & _)].
- apply(remaining_setter_rows en s site _ b ls rt Me Visit H Fw S R Enter).
intros x key' value' [= <- <- <-];apply(Legacy site s _ key value b ls rt Visit H Fw S R Enter).
+ destruct site;try contradiction;destruct H as[-> ->];reflexivity.
+ discriminate.
+ discriminate.
+ exact Logic.I.
- exact(registered_code_mark input ctxt s0 k en site s key value b ls rt D Root Rows Visit H Enter). }
apply(remaining_setter_rows en s site xs b ls rt Me Visit H Fw S R Enter).
intros x key value ->;destruct(classic (x=gas_load(strlit "ts")24))as[->|Other].
+ assert(Mark:destruction_mark_setter site=true)by(destruct site;try contradiction;destruct H as[-> ->];reflexivity).
destruct(delegated_destroy_site destruction_mark_setter en s site (proj1 destruction_mark_scope)(proj2 destruction_mark_scope) (proj1 Me) Visit Mark)as(w & Hit & Path).
exfalso;exact(empty_destroy_no_mark w s site (path_mapped _ _ _ _ Me Hit)(Destroy w Hit) (Qz1029.lreach_reached _ _ _ _ Path) Mark).
+ destruct(pair_setter site)eqn:Pair.
2:{ assert(ColdRow:x<>gas_load(strlit "ev")168)by(intros ->;apply Cold;eauto).
destruct Insert as[Legacy|(_ & Rows)].
- exact(Legacy site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow Logic.I).
- apply(Rows site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow);intros ->;apply NoCode;eauto. }
pose proof(pair_setter_name site x key value H Pair)as LocalArg.
destruct LocalArg as(name & -> & N);exact(local_authorization_rows input ctxt s0 k en site s name key value _ D Root Keys Carry Visit H S R N).
Qed.

Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1eb5 Qz1e0a Qz1eb3 Qz1de7 Qz1de6 Qz1ebe Qz1de1 Qz1dc9 Qz1eee Qzc4 Qz1eed Qz1ebf Qz1e81 Qz1dda Qz1dde Qz1ddd Qz1dd9 Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz1d0 Qz1dd Qz15 Qzf20 Qzd6c Qz1e Qzd Qzf Qz1e3 Qz2ef.
Import Qz1ef1.
Import Qz1e7d Qz1ef2 Qz1ddb Qz17aa Qz1a0 Qz30f Qz1029 Qz125c Qz1265 Qz1038.
Import Qz1ef3.
Theorem empty_delegation_reader_rows {F}(en:state 64 F):
code en=guest_table ->
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->empty_transaction_storage writer) ->
warm_registration en ->ready_physical_writer_inputs en ->code_mark_registration en ->account_mark_registration en ->empty_authorization_source_rows en.
Proof.
intros C Journal Destroy Warm Physical Code Account.
exact(conj Journal(conj Destroy(conj Warm(conj Physical(or_intror(conj Code(account_entries_supply_rows en C Account))))))).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e7e Qz1eb7 Qz1eb4 Qz1e7c Qz1e5f Qz1ef3 Qz1ef1 Qz1dc7 Qz85c Qz1e7d Qz1e7a Qz1eb6 Qzd80 Qze0e Qzd77 Qzf20 Qz15 Qz1dd Qz1d0 Qz1029 Qz125c Qzd Qzf Qzb Qz1038 Qza01 Qz30f.
Import Qz1ef2 Qz1eee Qz1eed Qz1e0a Qz1dcc Qzd6c Qz1773 Qz1dd9 Qz1ddb Qz1de7 Qz26 Qz1e Qz1e3.
Import finite_map.
Import Qz318f.
Theorem empty_delegation_catalog_rows input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->reader_catalogs en ->ready_gate_mutations en ->
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->empty_transaction_storage writer) ->
warm_registration en ->empty_authorization_source_rows en.
Proof.
intros D start Root Cats Mut Journal Destroy Warm.
pose proof(path_code Qz15.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as C.
destruct(reader_catalog_registrations en C Cats)as(Reads & Accounts & Codes).
exact(empty_delegation_reader_rows en C Journal Destroy Warm
(ready_gate_reader_writers input ctxt s0 k en D Root Reads Mut) Codes Accounts).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f79 Qz85b Qz257 Qz37d Qzd9f Qza1 Qz136 Qz1ef2 Qz1dda Qz1dd7 Qz1ffb Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz1e3 Qz1d0 Qz30f Qz1dd Qz15 Qz12dc Qz1ca0 Qz1ca4 Qz1e Qzf Qzd Qz1ca7 Qz2ef Qz45f Qz26 Qz777 Qz1e2 Qz3ba Qz12c Qz85a Qz1e1e Qz1c9c.
Import Qz875 Qzaf Qz98a Qz1ffc Qz255 Qz1ca6 Qz1b40 Qz1f78 Qz788 Qz4f8 Qz861 Qz85f Qz860 Qz1b3f.
Import Qz2c4 Qz2e4 Qz7ca Qz9f4 Qz2003 Qz2000 Qz2007.
Import Qz2008.
Definition empty_depth_authorizations {F}(en:state 64 F):=forall ev msg te count,
active_child en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,
reached depth_prepare en deleg_body entry ->depth_recipient_words en msg /\empty_authorization_source_rows entry.

Theorem empty_local_delegation_frame input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
empty_depth_authorizations en ->reached Qz15.entry_call start depth_prepare en ->
reached depth_prepare en deleg_body entry ->guest_arenas en ->active_child en ev ->scratchStart<=w2n ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->table_writes_separate deleg_body entry addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order Away.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(delegation_requires_authorizations en entry ev msg Me Ev Cells Message Deleg)as(te & count & Te & Count & Pos).
destruct(Raw ev msg te count Ev Low (proj1 Cells) Message Ext Te Count Pos entry Deleg)as(Recipient & Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(depth_recipient_seed en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(authorization_table_inputs_sound input ctxt s0 k entry D At
(empty_authorization_source_rows_sound input ctxt s0 k entry ev D At Active Low (proj1 Cells)
(fun v V=>depth_observed_arenas start en v decode_call M (declaration_base _ _ _ D)Depth Arena
(reached_trans _ _ _ _ _ _ Deleg V)eq_refl) Seed Inputs))as Tables.
apply(delegation_nonhash_footprint input ctxt s0 k entry ev addr D At Active High Away).
intros q u f xs b ls rt Visit Here Class Diff Enter;destruct(delegation_cases f Class)as[->|[->|Other]].
- exact(heap_table_constructor_writes start u q xs b ls rt addr M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit) Here Enter High).
- exact(delegation_nibble_writes input ctxt s0 k entry q u xs b ls rt addr D At Visit Here Enter High).
- exact(authorization_writer_sound input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(layout_writer_sites entry (path_code _ _ (proj1 M) _ _ At) Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
End Qz319d.

Module Qz319e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.

Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.
Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1e07 Qz1de7 Qz1e08 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz1e09 Qzec6 Qz34e Qz310 Qz342 Qz255 Qz987 Qzc4 Qzd8d Qza0f Qz1dbf Qz1700 Qz1265 Qz988 Qzd81 Qz12dc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz96 Qz86f Qz1f78 Qz18dd Qzf20 Qz34e Qz2c4 Qz257 Qzddd Qz7ca Qz9f4 Qzdde Qz12c Qz2e4 Qz1d0 Qz1dd Qz15 Qza1 Qz1e Qzf Qzd Qz2ef Qz34c Qz1d6 Qz1a0 Qz9c Qz9b Qz26 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1ffd Qz9f5 Qz3ba Qz30c Qzd9f Qz37d Qz85b.

Import Qz2000.
Import Qz2003 Qz2c8d Qz1dc9 Qz1ebe Qz1b3f Qz4f8 Qz36b Qzec0 Qz209 Qze0d Qz18ce Qz18cb Qz85c Qz1029 Qz30f Qz1f78.

Import Qz45f Qz5e2 Qz350 Qz2c8b Qz2007 Qz2002 Qz5dd Qz1fff Qz4b6 Qz353 Qz1db Qz351 Qz9eb.
Import Qz318e Qz1eb4 Qz1e7c Qz1e7d Qz1e7a Qz1dcc Qzd6c Qz1773 Qz1e7e Qz1e3 Qz125c Qz2005 Qzd80 Qzd77.

Import Qz318f Qz2008 Qz1eb3 Qz1eb5 Qz1eb7 Qz1eed Qz1e0a Qz1e5f Qz1dc7.
Local Opaque evaluate guest_table guestAst.

Import Qz3190 Qza14 Qz1029 Qz12dc.
Import panProps.
Import Lia.

(* A completed preparation pays for all of its descendants at the same cut. *)
Lemma writer_clock {F} root (start:state 64 F) lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(reached_return_time _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn [snd] in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
End Qz319e.

Module Qz319f.
Import Qz3192 Qz3199.
Import Qz319d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f78 Qz1f79 Qz85b Qz257 Qz37d Qzd9f Qza1 Qz136 Qz4f8 Qz1ef2 Qz1dda Qz1dd7 Qz1ffb Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz1e3 Qz1d0 Qz30f Qz1dd Qz15 Qz861 Qz12dc Qz1ca0 Qz1ca4 Qz1e Qzf Qzd Qz1ca7 Qz2ef Qz45f Qz26 Qz777 Qz1e2 Qz3ba Qz12c Qz85a Qz1e1e Qz1c9c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz875 Qzaf Qz98a Qz1ffc Qz255 Qz1ca6 Qz1b40 Qz1f78 Qz788 Qz4f8 Qz861 Qz85f Qz860 Qz1b3f.
Import Qz2c4 Qz2e4 Qz7ca Qz9f4 Qz2003 Qz2000 Qz2007.
Import Qz2008 Qz319e Qz3190 Qza14 Qz318f.
Open Scope N_scope.
Definition exited_authorizations {F}(start:state 64 F)lower:=forall prep en,
reached Qz15.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
lower+1<=clock(snd(evaluate(preparation,prep))) ->empty_depth_authorizations en.

Theorem catalog_exited_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
ready_timed_writer_sites start(lower+1) ->exited_authorizations start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same ClockEnd ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(reached_return_time _ _ _ _ ToEntry)as Bound.
destruct(ready_timed_at_zero entry(ready_writers_above_exit entry (lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat & Gate & J & Dt & W).
exact(empty_delegation_catalog_rows input ctxt s0 k entry D (reached_trans _ _ _ _ _ _ At ToEntry) Cat Gate J Dt W). }
exact(prepared_positive_recipient input ctxt s0 k prep en lower ev msg te count D U P
(catalog_open_recipients start (lower+1) M (declaration_base _ _ _ D) U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End Qz319f.

Module Qz31a0.
Import Lia.
Import Base.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz15 Qz1d0 Qz1dd Qz79a Qz30f Qza1 Qz9a3 Qze6e Qz988 Qzeeb Qz1b41 Qz483 Qza14 Qz12dc Qz1e Qz7ca.
Local Open Scope N_scope.
Local Opaque evaluate.

(* The tables of the setter calls made at clock [c] or above, inside a dispatch preparation that finishes.
   [c] is the cut of the release and pair facts: a preparation that ends at [c-1] calls its setters at [c] or above. *)
Definition setter_tables_from {F}(start:state 64 F)(c:N):Prop:=
forall en r fin,reached Qz15.entry_call start dispatch_body en ->
evaluate(dispatch_body,en)=(r,fin) ->finish_or_error r ->c<=clock fin+1 ->
forall site s xs b ls rt,reached dispatch_body en site s ->calls_here site(strlit "htab_set")xs ->
Qz1d0.entry_call s(strlit "htab_set")xs b ls rt ->c<=clock s ->
forall field h tab key,field_table_entry(set_locals ls(dec_clock s))field h tab key ->
bounded_setter_table(set_locals ls(dec_clock s))tab \/reusable_setter_table(set_locals ls(dec_clock s))tab.

(* The same at every cut where the releases and pairs are known. *)
Definition setter_tables_at_cuts {F}(start:state 64 F):Prop:=
forall lower,unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->setter_tables_from start(lower+1).

Lemma setter_tables_up {F}(start:state 64 F) c d:
c<=d ->setter_tables_from start c ->setter_tables_from start d.
Proof.
intros Le H en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter Time.
exact(H en r fin At Run Flow ltac:(lia) site s xs b ls rt Hit Here Enter ltac:(lia)).
Qed.

Lemma setter_tables_next {F}(start:state 64 F) c:setter_tables_from start c ->setter_tables_from start(c+1).
Proof. exact(setter_tables_up start c (c+1) ltac:(lia)). Qed.

Lemma setter_tables_untimed {F}(start:state 64 F) c:
reached_dispatch_setter_tables start ->setter_tables_from start c.
Proof.
intros H en r fin At _ _ _ site s xs b ls rt Hit Here Enter _.
exact(H en site s xs b ls rt At Hit Here Enter).
Qed.
(* For the old packages, which still have the tables at every setter call. *)
Coercion setter_tables_untimed:reached_dispatch_setter_tables >-> setter_tables_from.

Lemma finished_inside {F} root(en fin s z:state 64 F) r q p:
evaluate(root,en)=(r,fin) ->reached root en p s ->evaluate(p,s)=(q,z) ->clock fin<=clock z.
Proof. intros Run Hit Inner;pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Inner in T;exact T. Qed.

Lemma last_inside {F} root(en s z:state 64 F) q p:
reached root en p s ->evaluate(p,s)=(q,z) ->clock(snd(evaluate(root,en)))<=clock z.
Proof. intros Hit Inner;pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Inner in T;exact T. Qed.

Lemma exit_inside {F} root(en fin s:state 64 F) r p:
evaluate(root,en)=(r,fin) ->reached root en p s ->clock fin<=clock(snd(evaluate(p,s))).
Proof. intros Run Hit;pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run in T;exact T. Qed.

(* A call inside a run is made at least one tick above the end of the run. *)
Lemma call_above_exit {F} root(en fin s:state 64 F) r site f xs b ls rt:
evaluate(root,en)=(r,fin) ->reached root en site s ->calls_here site f xs ->
Qz1d0.entry_call s f xs b ls rt ->clock fin+1<=clock s.
Proof.
intros Run Hit Here Enter.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[q z]eqn:E.
pose proof(finished_inside _ _ _ _ _ _ _ _ Run (entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter) E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Z;change(clock z<=clock s-1)in Z.
destruct Enter as(vs & _ & _ & Tick);lia.
Qed.

Lemma timed_setter_frames {F}(start en fin:state 64 F) r c addr:
setter_tables_from start c ->reached Qz15.entry_call start dispatch_body en ->
evaluate(dispatch_body,en)=(r,fin) ->finish_or_error r ->c<=clock fin+1 ->
reusable_dispatch_setters en addr.
Proof.
intros Sites At Run Flow Exit site s xs b ls rt Hit Here Enter field h tab key Fields;left.
pose proof(call_above_exit _ _ _ _ _ _ _ _ _ _ _ Run Hit Here Enter)as T.
exact(Sites en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter ltac:(lia) field h tab key Fields).
Qed.
End Qz31a0.

Module Qz31a1.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Import Qz2ef Qz96 Qz12dc Qz1ffb Qz1ca6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz861 Qz866 Qz867 Qz868 Qz865.
Import Qz864 Qz870 Qz869 Qz873 Qz875 Qz788 Qzaf.
Import Qz4db Qz2ca Qz4a1 Qz49f Qz49e.
Import Qz876 Qz1ffb Qz1ca6 Qz777 Qz1b41 Qze6e.
Import Qz2008.
Definition root_actions_at {F}(start en:state 64 F):=forall ev rec msg,
reached Qz15.entry_call start depth_prepare en ->singleton_root en ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->scratchStart<=w2n rec ->
w2n msg+176<=scratchStart ->gas_cell en ev 112=panSem.Word msg ->guest_arenas en ->depth_tag_actions en ev rec.
End Qz31a1.

Module Qz31a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1f62 Qz1f72 Qz1f71 Qz13e8 Qz206 Qz207 Qzfc5 Qzf58 Qz70 Qz2c4 Qz2df Qz7ca Qzeb Qz2018 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qz2ea4 Qz1e33 Qzf Qz1feb Qz15 Qz6f.
Import Qz2ea5.
Import Qz2ea8 Qz2eec Qzf20 Qz782.
Import Qz45e.
Import Qz1c5b Qz2ec5 Qz2ec3 Qz2ec2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.


Lemma packet_prefix_lift {F}(P:state 64 F->Prop) head x:
live_history P head x ->live_history (fun u=>P u /\live_history P head u) head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run (conj La H) _).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition payment_packet {F}(start:state 64 F) bs tx msg fence first x:=
packet_full_head start x /\receipt_packet_stack x msg /\packet_owner x bs tx msg fence first /\receipt_order x.

(* Prove buffer placement on a prefix once its packet floors are known.
   The packet step calls this only for the already completed prefix. *)
End Qz31a2.

Module Qz31a3.
Import Qz476.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f62 Qz1b7f Qz1f73 Qzd77 Qz13e7 Qz13e8 Qz13e2 Qz13eb Qz1b30 Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qz36a Qzd9f Qz26 Qz13d6 Qzd6c Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz2df Qz2ef Qz1c59 Qz1c5b Qz7ca Qzeb Qz1928 Qz1c06 Qz1c4a Qz2018 Qz2008 Qz1ee8 Qz1b41 Qz1c02 Qz1d0 Qza0 Qza1 Qz3060 Qz2ec4 Qz30e1 Qz2eec Qz2ec3 Qz2ec5 Qz2ec2 Qz30e2 Qz30e5 Qz782 Qz1e3 Qzf Qz1feb Qz15 Qz6f Qz352.
Import Qz2ea5.
Import Qz31a2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Protected.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Definition storage_chains (x:state 64 F) :=
forall ev rec tail,current_chain x ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first x ((ev,rec)::tail).
Definition protected_driver (x:state 64 F) :=
packet_full_head start x /\receipt_packet_stack x msg /\packet_owner x bs tx msg fence first /\receipt_order x /\
storage_chains x.
End Protected.

(* Frame-local writers preserve the active continuation. A single
   storage postcondition on that chain covers every chain at the next head. *)
Lemma stationary_chains (start x a u y:S) root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first:
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
nested_frames root stack ((ev,rec)::tail) ->spill_chain x ev rec ((ev,rec)::tail) ->
launch_chain start x root rec stack ->xinv ev rec tail l u ->observed_equal a u ev rec ->
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Entry End Time Nest Spill Launch Xu Obs Su.
pose proof(xinv_data u y root stack ev rec tail l Nest (f_equal(@memory_globals _)End)(f_equal(@memaddrs 64 _)End)Xu)as Xy.
assert(O:observed_equal x y ev rec).
{ intros addr A;rewrite(f_equal(@memory 64 _)End:memory y=memory u),<- (f_equal(@memory 64 _)Entry:memory a=memory x);exact(Obs addr A). }
pose proof(proj1(proj1 Xy))as(Ey & Cy & _).
destruct(preserve_driver_chains start x y root stack ev rec tail Nest Spill Launch Time O)as(Sp & _).
intros e r rest (E' & R' & C').
unfold active_child in Ey;rewrite Ey in E';injection E' as <-;rewrite Cy in R';injection R' as <-.
pose proof(chain_determined y ev rec _ Sp _ C')as Eq;injection Eq as <-.
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first u y _ End Su).
Qed.

Theorem protected_priced input ctxt s0 k (x a u y:S) bs pl rows n bo arr tx log buf msg fence first (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call a ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Price Fetch Call Before After (Full & Old & Owned & Order & Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _) & Pack).
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l & X) & _).
assert(Ca:current_chain a ev rec tail).
{ pose proof(f_equal (@globals 64 _) Entry:globals a=globals x)as G.
unfold current_chain;rewrite G;exact(conj E(conj Cur(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Entry) Spill))). }
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(reserved_chain_mg x a bs tx msg fence first _ (f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry) R)as Ra.
pose proof(storage_priced input ctxt s0 k a u root stack ev rec tail op l bs pl rows n bo arr tx log buf msg fence first
D Site Price Fetch Ma Nest Xa Call Before After Ra Ca (receipt_order_frame x a Entry Order)
(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Entry (Store ev rec tail Cx)))as Su.
destruct(packet_owner_frame x a bs tx msg fence first Entry Owned)as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & _).
pose proof(receipt_order_frame x a Entry Order)as Ord.
pose proof(fun Q=>packet_priced input ctxt s0 k a u root stack ev rec tail op hp l Q D Site Price Fetch Ma Nest Xa Hp Hi Ca Call)as Step.
destruct(Step (above_message msg)(conj(packet_stack_frame x a msg Entry Old) Ord))as(Xu & Obs & _).
exact(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs Su).
Qed.

Section Prefix.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition payment_packets (Live:S->Prop):=
forall x,live_history Live head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->payment_packet start bs tx msg fence first x.
Definition storage_transitions (Live:S->Prop):=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->storage_chains bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem protected_chains input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(lower<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_packets start head lower bs tx msg fence first Live ->
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
forall z,live_history Live head z ->enters_loop frame_guard z=true ->lower<=clock z ->
storage_chains bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros D start At Before After Seed Packets Steps z History On Time.
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(proj2(proj2(proj2(proj2(Seed Time))))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qz2df.frame_loop_enter x Enabled)as(w & Guard & NZ & Cl).
destruct(Packets x Previous Enabled ltac:(lia))as(Full & Stack & Owner & Order).
assert(Old:protected_driver start bs pl rows n bo arr tx log buf msg fence first x)
by exact(conj Full(conj Stack(conj Owner(conj Order(IH Enabled ltac:(lia)))))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(source_work_total statement_steps frame_iteration (dec_clock x))as(j & W).
destruct(Steps x y j Past Enabled Run On Time W Lx Previous (Ly On) Old)as(Clean & Other).
destruct(classic(cleanup_step(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(classic(priced_stack_at a op))as[Price|Rest].
+ exact(protected_priced input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia) Price Fetch Call Before After Old).
+ exact(Other pc u op NC Pc Site Fetch Call End Rest).
Qed.

Theorem protected_sites input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(lower<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_packets start head lower bs tx msg fence first Live ->
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
receipt_packet_cases start head lower bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At Before After Seed Packets Steps.
apply(storage_head_sites start head lower bs pl rows n bo arr tx log buf msg fence first Live);[lia|].
intros z _ On Time _ History.
exact(protected_chains input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D At Before After Seed Packets Steps z History On Time).
Qed.

Theorem placed_storage_initial input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start driver head ->
unpaired_releases_from Qz15.entry_call start(cut+1) ->saved_pair_words Qz15.entry_call start(cut+1) ->
cut<=clock head+1 ->root_structure head ->root_operand_placement head ->beacon_packet_fields head ->
(root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head) ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head) ((ev,rec)::tail)) ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head).
Proof.
intros D start At U P Low Root RootPlace Seed Head.
pose proof(singleton_banked start(initial_frames head)Root
(allocated_root_seed input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
specialize(Head Root Seed).
split;[|split;[exact(receipt_packet_start head msg Root Seed)|]].
2:{ split;[|exact(conj(receipt_order_start head Root Seed)Head)].
destruct Bank as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _).
destruct(Head ev rec tail (conj E(conj Cur Spill)))as((ws & item & _ & _ & _ & Tables) & _).
exact(packet_owner_start head bs tx msg fence first _ Root Seed Tables). }
refine(root_full_head start (initial_frames head) Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e & r & tail & root & stack & Exec & _).
pose proof(proj1 Exec)as(A & C & _).
unfold active_child in Ev,A;rewrite Ev in A;injection A as <-;rewrite Cur in C;injection C as <-.
destruct(Seed ev rec Ev Cur)as(l & Packet & Place & Slot & _).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
Qed.
End Qz31a3.

Module Qz31a4.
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
Import Qz1cd1 Qz1f0b Qz1cd5 Qz1518 Qzd77 Qz12c Qz257 Qz1622 Qz207 Qz36a Qz342 Qz9af Qz1719 Qz9b0 Qz1dd Qz1d0 Qz130e Qz2ec5 Qz31a3 Qz30e5 Qz30e6 Qz1623 Qzf Qz819 Qz15 Qza01 Qz166e.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_setup:
before_cut tail_marker invokes_dispatch before_driver_init frame_loop=false.
Proof. vm_compute;reflexivity. Qed.

Lemma loop_cache_workspace input ctxt s0 k sys ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_loop sys ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->
witness_cache_after_workspaces start ws /\exists kb,
FLOOKUP(globals sys)evm_key_name=Some(ValWord kb) /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe loop_after_setup Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ sys Cs (proj2 ws_pointer_after_init) From))in Ws.
split.
2:{ destruct(key_before_world_at_tail input ctxt s0 k st D Visit)as(key & world & Named & Other & Room).
exists key;split;[|rewrite Other in Ws;injection Ws as <-;exact Room].
rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ sys Cs eq_refl From));exact Named. }
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Visit)
as(hp & other & bs & item & _ & _ & _ & _ & _ & Work & (Name & _) & _).
rewrite Ws in Name;injection Name as <-;exact Work.
Qed.

Local Opaque guestAst guest_table.

Theorem pop_storage_seed input ctxt s0 k x child rec frames bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start frame_loop x ->
current_chain x child rec frames ->w2n bs<=w2n log ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
exists ws kb,witness_cache_after_workspaces start ws /\
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions x ((child,rec)::frames)).
Proof.
intros D start builder Site C Before (Full & Floor & Own & Order & Store).
pose proof(Store child rec frames C)as Entry.
destruct(proj1 Entry)as(ws & item & Loc & Placed & Cache & Group).
pose proof Group as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof Cache as(top & _ & _ & _ & _ & Name & (_ & Tab) & _ & Room & Ready).
destruct(loop_cache_workspace input ctxt s0 k x ws D Site Name)as(Work & kb & Key & PW).
pose proof(block_key_above_record bs ltac:(lia))as KeyLo.
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child0 & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,cache_regions ws item b len ->
w2n ws<=w2n b /\(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b)).
{ intros b len [(-> & ->)|Seg];[lia|].
pose proof(ready_segments_above x top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
exists ws,kb;split;[exact Work|split;[exact Key|]].
refine(store_bundle_entry x bs pl rows n bo arr tx log buf msg fence first _ ws item kb Entry _
(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own))child rec frames C) Before _).
- destruct Own as(owns & Rt & All).
exists owns;split;[exact Rt|].
intros p r J b len A;exact(conj(All child rec frames C p r J b len A)(Floor child rec frames C p r J b len A)).
- refine(cache_owned_return x ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
Qed.
End Qz31a4.

Module Qz31a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz2faa Qz2f9a Qz209e BBCopy Qz2098 Qz2088 Qz202a Qz1f71 Qz45f Qz13e3 Qz26 Qz2f9c Qz1e Qz7ca Qz304a Qz3020 Qz3049 Qzf Qz3024 Qz15 Qz2f91 Qz2f99 Qz2fb3 Qz2fb4 Qz2fc5 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Lemma payment_dispatch8 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
published_launches start lower ->memory_outside_range start lower ->bb_disp_res8 start lower.
Proof.
intros D start U P Warm LightSites Launch Memory head x y j At Past On Step Next Cut Bx W pc u op a
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena.
destruct(classic(payment_light_writer a(w2n op)))as[Light|Heavy].
{ apply(disp_observed_lift _ _ _ _ _ Bx Step Ey P2).
intros ev rec Ex Pb Fr Gap.
exact(payment_light_watch input ctxt s0 k lower D U P Warm LightSites head x y j At Past On Step Next Cut Bx W
pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Light ev rec Ex Pb Fr Gap Arena). }
assert(Other:~List.In(w2n op)[84;93;59;63;49;71]).
{ intro I;apply Heavy;unfold payment_light_writer.
repeat destruct I as[E|I];try contradiction;symmetry in E;tauto. }
pose proof(account_cases (dec_clock x)y j pc op AS NC Pc Fetch N1 N2 NK Other)as Cases.
unfold unhandled_bytes in Cases;rewrite !List.in_app_iff in Cases.
assert(NCp:~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x))).
{ intros([E|I] & C);[apply Heavy;unfold payment_light_writer;assert(Ca:copy_ready a)by exact C;symmetry in E;tauto|exact(Skip(conj I C))]. }
destruct Cases as[I|[I|[I|I]]].
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+ apply in_or_app;left;exact I.
+ intro C;exact(NCp(conj I C)).
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+ apply in_or_app;right;exact I.
+ intro C;apply Heavy;assert(Ca:copy_ready a)by exact C;unfold payment_light_writer;tauto.
- exfalso;apply Heavy;unfold payment_light_writer;destruct I as[E|[E|[]]];symmetry in E;tauto.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(classic(banked_buffer_head start y))as[Done|Missing];[exact Done|].
refine(published_buffer_bank _ x a y lower M (Qz45f.declaration_base _ _ _ D) U P Cut Site eq_refl _ _ Bx _).
+ rewrite Body,Ey;exact(N.le_refl _).
+ pose proof(evaluate_clock _ _ _ _ Step)as T0;change(clock(dec_clock x))with(clock x-1)in T0;lia.
+ intros ev rec tail root stack Chain Current Nest Buf.
destruct(Launch head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I
ev rec tail root stack Chain (executing_stack_data x a ev rec eq_refl Current) Nest Buf)as[Keep|(Pub & _)].
* exfalso;apply Missing;apply(disp_observed_lift _ _ _ _ _ Bx Step Ey P2).
intros e r Ex _ _ _.
pose proof Current as((V0 & R0 & _) & _);pose proof Ex as((V & R & _) & _).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym R)R0)as Q;injection Q as ->;exact Keep.
* rewrite Ey;exact Pub.
Qed.

Import Qz301f.
Lemma payment_dispatch4 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
selected_transfer_targets start lower ->all_creation103 start lower ->memory_outside_range start lower ->
bb_disp_res4 start lower /\payment_rejected start lower.
Proof.
intros D start U P Warm Sites Paid Cr Memory.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2 Sites))))))as Core.
pose proof(payment_launches input ctxt s0 k lower D U P Warm Core Paid Cr)as Launch.
pose proof(payment_dispatch8 input ctxt s0 k lower D U P Warm Sites Launch Memory)as DR.
pose proof(selected_from_head_fields input ctxt s0 k lower D M U P Warm(nonlaunch_creation _ _ Cr))as Fields.
pose proof(selections_of_index _ _ M(selections_of_warm input ctxt s0 k lower D M U P
(selected_before_warm _ _ M Fields)))as W4.
pose proof(lookup_call_part _ _(lookup_account_part _ _ _ Core))as B1.
pose proof(selected_transfer_legacy _ _ Paid)as G2.
split.
{ exact(priced_read_dispatch input ctxt s0 k lower D U P (priced_handles _ _ (core_handles _ _ B1)) Warm
(selected_cc input ctxt s0 k lower D U P B1 Warm G2
(selected_call input ctxt s0 k lower D U P B1 Warm G2
(creation_residuals13 input ctxt s0 k lower D U P Warm W4 DR)))). }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena I Missing.
assert(Cases:(w2n op=244 \/w2n op=250) \/w2n op=242 \/w2n op=241 \/(w2n op=240 \/w2n op=245)).
{ unfold launch_bytes in I;cbn[List.In]in I;intuition congruence. }
destruct Cases as[E|[E|[E|E]]].
- refine(priced_read_dispatch_watch input ctxt s0 k lower D U P (priced_handles _ _ (core_handles _ _ B1)) Warm
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(selected_cc_watch input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(selected_call_watch input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(creation_residuals13_watch input ctxt s0 k lower D U P Warm W4
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
Qed.
End Qz31a5.

Module Qz31a6.
Import Qz30c Qza01 Qz20e8.
Import Qz2744.
Import Qz20f6 Qz20f5 Qzd6c.
Import Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qzd Qz20ec Qz20f1.
Import Qz20eb.
Import Qz20bf Qz20b7.
Import Qz20b3.
Import Qzb.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzf Qz1e Qz2c4 Qz1d0 Qz207.
Import Qz206.
Import Parameters.
Import SourceSemantics.
Import Qzfa.

Import Qz207.
Import Qz1c19 Qzfc5 Qzaf Qz7cd Qz13d6 Qz1e3.
Import Qz2083 Qz20d0 Qz1ae5 Qz120c Qzf33 Qzd9f Qz13e3 Qz1b2b Qz362 Qz12c Qz200 Qz96 Qza0 Qz2ef.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74.
Import Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30 Qzdff.
Import Qz2084 Qz1cb2 Qz45e Qz1ce8.
Import Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9 Qz199c Qz1928 Qz207e Qzf58 Qz2df Qz274 Qz6f Qzeb Qz70 Qz203 Qzc4 Qz1925 Qzfc2 Qz774.
Import Qz274d Qzc46 Qz130e.
Import Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342 Qz2e78 Qz846 Qz31a4 Qz26 Qz45f Qz1e Qz7ca Qz1f72 Qz1f71 BBCopy.
Import Qz20b7 Qz20eb Qz20b3 Qz20b2 Qz2119.
Import SourceSemantics Parameters.
Import Qz2fc5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The only gas and alignment facts the range descent still consumes. Each
   debit may use the meter on every strictly earlier driver state. *)
Definition range_debits (start:state 64 HostMemory.HostMemory) lower:=
forall head x y,reached Qz15.entry_call start driver head ->
Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->past_meter head (clock y) ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.




Definition range_blocks (start:state 64 HostMemory.HostMemory) lower:=
forall head x,reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->
enters_loop frame_guard x=true ->lower<clock x ->local_block x.

(* Bank preservation at a cut may use the memory premise at that same cut. *)



Lemma past_meter_later (head:state 64 HostMemory.HostMemory) low high:
low<=high ->past_meter head low ->past_meter head high.
Proof. intros Le P x Past On Time;exact(P x Past On ltac:(lia)). Qed.

Theorem range_meter input ctxt s0 k lower cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=cut ->range_debits start lower ->range_blocks start lower ->
forall head,reached Qz15.entry_call start driver head ->
metered_head(Qz2df.initial_frames head) ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->banked_buffer_head start x) ->
past_meter head cut.
Proof.
intros D start U P Low Debits Blocks head Root Seed Banks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Go:forall n c,clock head<=c+n ->cut<=c ->meter_steps head c).
{ induction n as[|n IH]using N.peano_ind;intros c Span Le.
- intros x y Past On Run Next Time.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head y
(Qzf58.prefix_next head x y Past On Run)));lia.
- pose proof(meter_past head (c+1) Seed (IH (c+1) ltac:(lia) ltac:(lia)))as Prev.
refine(local_meter_sound start head lower c M (declaration_base _ _ _ D) Root U P ltac:(lia)
(fun x Past On Time=>Banks x Past On ltac:(lia)) _).
refine(writer_meter_sound input ctxt s0 k head c D M Root
(fun x Past On Time=>Blocks head x Root Past On ltac:(lia)) _).
intros x y Past On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
exact(Debits head x y Root Past On Run Next ltac:(lia)
(past_meter_later head (c+1) (clock y) ltac:(lia) Prev) Bank Arena base credit Meter Cap j Work Pending). }
exact(meter_past head cut Seed (Go (clock head) cut ltac:(lia) (N.le_refl _))).
Qed.

(* At a metered head every copy or log dispatch is in range, so the premise
   for out-of-range dispatches follows by descending on the clock cut. *)
End Qz31a6.

Module Qz31a7.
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
Import Qz1cd1 Qz1f0b Qz1cd5 Qz1518 Qzd77 Qz12c Qz257 Qz1622 Qz207 Qz36a Qz342 Qz9af Qz1719 Qz9b0 Qz1dd Qz1d0 Qz130e Qz2ec5 Qz31a3 Qz30e5 Qz30e6 Qz1623 Qzf Qz819 Qz15 Qza01 Qz166e.
Import Qza02 Qz20b7 Qz2c4 Qzf58 Qz70 Qz2df Qz9fa Qz9b Qz31a4 Qz1e Qz1e3 Qz9fb Qz846 Qz1f72.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_block_setup:
before_cut tail_marker invokes_dispatch before_driver_init frame_loop=false.
Proof. vm_compute;reflexivity. Qed.

(* The block record is allocated by state_init and its pointer is fixed
   afterwards, so its room below the heap limit holds at every loop head. *)
Theorem initialized_loop_block input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_loop s ->local_block s.
Proof.
intros D start Root.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe loop_after_block_setup Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & _ & Hi & bs & tab & B & _ & _ & Gap & End & _).
exists bs;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B.
- change(w2n heap_limit)with scratchStart in Hi;lia.
Qed.
End Qz31a7.

Module Qz31a8.
Import Qz12c.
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
Import Qz15 Qzede Qz95c Qz7ca Qz257 Qz37d Qz312 Qz2df Qz1d0 Qz1dd Qzd Qzf Qz26 Qz377 Qz45f Qz136 Qz33e Qz2c4 Qzd9f Qz1e3 Qza0 Qz207 Qz206.
Import Qz13d3 Qz111c Qz782 Qz70 Qzf58 Qz6de.
Import Qz13e8 Qz1230 Qz197c Qz122f Qzf0e Qz7cd Qzaf Qz13c8 Qz869 Qz788 Qz13d6 Qz5dd Qz3bb Qz4af Qz341 Qz340 Qzef0 Qz1e2 Qz96 Qzc4 Qz1e Qz2d0 Qz36b Qzec0 Qz2ef Qz34e Qz9c Qz9d.
Import Qz1b3d Qz1b41 Qzfc5 Qz175d Qz11ad Qz115d Qz1b33 Qzc Qz95b Qz30f Qz791 Qz2ac5 Qz87a ProtectedGlobal Qz258 Qz351 Qz6f Qzeb Qz3ba.
Import lemmas.
Import Qz2dd Qz2da Qz2d6.
Import Qz2e6 Qz165 Qz164 Qz12c Qzf Qzd Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz136 Qz9c.
Import Qz964 Qzda3 Qzb05 ProtectedGlobal Qz257 Qzee1 Qzee4 Qzb Qz2ef Qz9b Qz1a0 Qzdfd Qzd80 Qzc4 Qz1e.
Import Parameters.
Import Qz769 Qz4bb Qzb04 Qz200 Qz27f Qzb03.
Import Qz1b34 Qz3ba Qz6f Qzeb Qz4f8 Qzda1 Qzee5 Qz483 Qz378 Qza1 Qzda3 Qzc7 Qz4af Qz375 Qz18e Qz95b.
Import Qz1b3b Qz786 Qz785 Qz487 Qz505 Qza2 Qz30c Qz30f Qz489 Qz1930.
Import Qz1b3d Qz1b41 Qzfc5 Qz37c Qz1b83 Qzede Qz362.
Import Qz175e Qz11bf Qzfc2 Qz11ad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition empty_length {F}(s:state 64 F) ev:=gas_cell s ev 32=panSem.Word(n2w 0).
Lemma empty_length_data {F}(s t:state 64 F) ev:memory_globals t=memory_globals s ->empty_length s ev ->empty_length t ev.
Proof. intros E L;unfold empty_length,gas_cell in *;rewrite(f_equal fst E:memory t=memory s);exact L. Qed.
Lemma empty_length_cell {F}(s t:state 64 F) ev:(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) ->
empty_length s ev ->empty_length t ev.
Proof. intros K L;unfold empty_length;rewrite K by(unfold buffer_offset;auto);exact L. Qed.



Lemma quiet_empty_length {F}(s t:state 64 F)child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->empty_length s child ->empty_length t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(quiet_start_table_words s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_ & Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold empty_length,gas_cell in *;rewrite Fields by auto;exact P.
Qed.

(* Every driver opens with an empty EVM memory. *)
End Qz31a8.

Module Qz31a9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz1e Qzf Qz1d0 Qz178f Qz79c Qz79a Qz799 Qz793 Qz4ac Qz37b Qz96 Qz37d Qz956 Qz9d Qz9c Qz487 Qz489 Qzd9f Qzc4 Qz36b Qz136 ProtectedGlobal Qz257 Qz12c Qzb Qz2ef Qzf52 Qz2d0 Qz255 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatch_body.
Lemma preparation_funding_cell {F}(en:state 64 F) ev rec a:
separated_records ev rec [] ->scratchStart<=w2n rec ->
List.In a(root_funding_words ev rec) ->
scratchStart<=w2n a /\forall i,List.In i [48;56;80] ->a<>(ev+n2w i)%w.
Proof.
intros ((Floor & Roof & Align) & Gap & Tail) Low InA.
change(w2n ev+280<=2965299200)in Roof.
destruct InA as[<-|[<-|[<-|[]]]];split.
all:try(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
all:intros i [<-|[<-|[<-|[]]]] E;apply(f_equal w2n)in E;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem dispatch_direct_funding {F}(en:state 64 F) ev rec msg cap:
mapped en ->separated_records ev rec [] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->
forall q,direct_dispatch_store q=true ->preserves_phrase dispatch_body en(fun s=>root_credit s ev rec cap)q.
Proof.
intros M Geo Low Ev Link Ext q Mark;pose proof(proj1 M)as C.
destruct q;cbn [direct_dispatch_store]in Mark;try discriminate Mark.
intros s r t At Live Run Flow;pose proof(normal_store_flow _ _ _ _ _ Run Flow)as ->.
destruct(store_effect _ _ s t Run)as(dst & v & m & Dest & V & _).
pose proof(proj2(store_keeps_bindings s t _ _ Run))as Gl.
apply(root_credit_words s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct(preparation_funding_cell en ev rec a Geo Low InA)as(Floor & Apart).
unfold dispatch_direct in Mark;apply orb_true_iff in Mark as[Msg|Frm].
- destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as(w & ->).
apply(proj2(proj2(stored_word s t _ _ dst w Dest V Run))).
exact(proj1(dispatch_message_store_separate en s ev msg a _ _ dst (ValWord w) C Ev
(scalar_frame_access en ev 112 M (proj1 Geo) ltac:(lia) eq_refl) Link Ext Floor At Msg Dest V)).
- destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body
FEMPTY dispatch_frame_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad) At Frm v V)as(w & ->).
apply(proj2(proj2(stored_word s t _ _ dst w Dest V Run))).
destruct(dispatch_frame_offset _ _ Frm)as(i & Inside & Da);rewrite Da in Dest.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ C dispatch_keeps_ev At))as Same.
change(eval s (gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest.
rewrite(gas_address_eval s _ ev i (eq_trans Same Ev))in Dest;injection Dest as <-.
apply Apart;cbn in Inside|-*;tauto.
Qed.
End Qz31a9.

Module Qz31aa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qz257 Qz788 Qz873 Qz3ba Qz869 Qz3bb Qz1dd Qz870 Qz30f Qz1d0 Qzf Qz15.

Open Scope N_scope.
Local Definition current_record:=strlit "cur_cont".
Local Definition depth_record_calls:=enabled(checked_keys current_record).

Local Example depth_record_frame_checked:
forallb(entry_ok current_record depth_record_calls)(functions guestAst)=true /\
keeps_key current_record depth_record_calls depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem depth_jumpdest_record_order {F}(start entry caller:state 64 F)site args:
code start=guest_table ->
reached Qz15.entry_call start depth_prepare entry ->
reached depth_prepare entry site caller ->calls_here site(strlit "compute_jumpdests")args ->
ordered_record_globals(globals caller).
Proof.
intros Code At LocalVisit Here.
pose proof(path_code _ _ Code _ _ At)as EntryCode.
destruct(reached_depth_record_order start entry Code At)as(_ & rec & Current & Cap).
destruct depth_record_frame_checked as(Table & Body).
pose proof(proj2(reached_keeps_key current_record depth_record_calls Table depth_prepare entry _ _
EntryCode Body LocalVisit))as Same.
assert(Observe:depth_observer site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
unfold current_record in Same.
exists rec;split;[now rewrite Same|].
exact(depth_reached_order entry caller(w2n rec)site EntryCode Cap LocalVisit Observe).
Qed.
End Qz31aa.

Module Qz31ab.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Qz31aa Qz2ca Qz867 Qz4db Qz4a1 Qz49f Qz49e Qz96 Qz136 Qzc0 Qz36a Qz4ac Qz37b Qz1e Qz36b Qz1d0 Qzf Qza0 Qz2ef Qz15 Qz3ba Qz79a Qz1e3 Qz30f Qz489 Qz869 Qz788.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem depth_bitmap_preserves_credit {F}(start depth en:state 64 F) ev rec cap:
mapped start ->reached Qz15.entry_call start depth_prepare depth ->
reached depth_prepare depth dispatch_body en ->separated_records ev rec [] ->
forall site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args.
Proof.
intros M Depth Inside Geo site args Here s b ls rt r t At Live Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Inside At)as Visit.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Depth Visit))as Ms.
destruct(depth_jumpdest_record_order start depth s site args (proj1 M) Depth Visit Here)as(actual & Cur & fp & sp & Fp & Sp & Range).
rewrite(proj1(proj2(proj1 Live)))in Cur;injection Cur as <-.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock s)) t ex (proj1 Ms) Run). }
destruct(bitmap_call_length s t args b ls rt v Ms Enter Run)as(len & -> & Len & Fit).
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock s)) t len fp sp v (proj1 Ms) Len Fit Fp Sp (proj1 Range) Run)
as(bm & _ & _ & End & Globals & Keep).
apply(root_credit_words s t ev rec cap Live).
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- intros a Cases;apply Keep;right.
destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof.
destruct Range as[Order Limit];destruct Cases as[<-|[<-|[<-|[]]]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz31ab.

Module Qz31ac.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz7cd Qz87a Qz87e Qz7ca Qzaf Qz3ba Qz15 Qz1d0 Qzf Qz1e Qz248.
Open Scope N_scope.
Definition depth_entry_observer(p:prog 64):=match p with
|Seq panLang.Skip (Dec m One _ (Dec t One _ _))=>bool_decide(m=strlit "msg") &&bool_decide(t=strlit "te")
|_=>false end.
Theorem timed_depth_entry_arenas {F}(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start depth_prepare en ->lower<=clock en ->guest_arenas en.
Proof.
intros M B U P At Cut.
refine(paired_source_arena depth_entry_observer start en depth_prepare lower _ _ _ _ _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros [];reflexivity.
- intros [] tail;reflexivity.
Qed.
End Qz31ac.

Module Qz31ad.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz31a9 Qz178f Qz79c Qz79a Qz791 Qz78b Qz78d Qz37b Qz4ac Qz790 Qz2ef Qz36b Qz37d Qz1d0 Qza0 Qz1e3 Qzd Qzf Qz178d Qz489 Qz1e Qz15 Qz487 Qz12c Qz255 Qz1dd Qz30f Qz248.
Open Scope N_scope.
Definition preparation_funding_call f:=leaves_active f && (fee_name f ||dispatch_reader f ||dispatch_mutates f).




Local Opaque evaluate guest_table dispatch_body.
End Qz31ad.

Module Qz31ae.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz31a9 Qz178f Qz79c Qz79a Qz791 Qz78b Qz78d Qz37b Qz4ac Qz790 Qz2ef Qz36b Qz37d Qz1d0 Qza0 Qz1e3 Qzd Qzf Qz178d Qz489 Qz1e Qz15 Qz487 Qz12c Qz255 Qz30f Qz1dd Qz248.
Open Scope N_scope.
Import Qz31ad Qz79d Qz7a3 Qz7a1 Qz78f Qz78e Qz785 Qz505 Qza2 Qz33f Qz30f Qz1dd.
Definition funding_dispatch_leaf (p:prog 64):=pure_statement p||direct_dispatch_store p.
Definition funding_dispatch_site (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>dispatch_call_site p f|_=>true end.
Example funding_dispatch_plan:invariant_check funding_dispatch_leaf preparation_funding_call dispatch_body=true /\
List.forallb funding_dispatch_site(invariant_sites funding_dispatch_leaf dispatch_body)=true.
Proof. vm_compute;split;reflexivity. Qed.


Local Opaque evaluate guest_table dispatch_body.


Definition preparation_account_invocations {F}(en:state 64 F) ev rec cap:=forall site f args,
List.In site(invariant_sites funding_dispatch_leaf dispatch_body) ->calls_here site f args ->dispatch_remaining_writer f=true ->
f<>strlit "compute_jumpdests" ->leaves_active f=true ->preserves_invocation dispatch_body en(fun s=>root_credit s ev rec cap)site f args.
Theorem preparation_credit_from_invocations {F}(start en:state 64 F) ev rec msg cap:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start dispatch_body en ->
separated_records ev rec [] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->preparation_account_invocations en ev rec cap ->
(forall site args,List.In site(invariant_sites funding_dispatch_leaf dispatch_body) ->calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args) ->
preserves_phrase dispatch_body en(fun s=>root_credit s ev rec cap)dispatch_body.
Proof.
intros M Base Root Geo Low Ev Link Ext Writes Bitmap.
pose proof(path_mapped _ _ _ _ M Root)as Me.
apply(checked_sites_sound dispatch_body en _ (fun x y=>root_credit_frame x y ev rec cap)
funding_dispatch_leaf preparation_funding_call dispatch_body (proj1 funding_dispatch_plan)).
- intros site I Q;apply orb_true_iff in Q as[Pure|Store].
+ exact(pure_funding_phrase dispatch_body en site ev rec cap (proj1 Me) Pure).
+ exact(dispatch_direct_funding en ev rec msg cap Me Geo Low Ev Link Ext site Store).
- intros site f args I Allow Here;apply Bool.andb_true_iff in Allow as(Active & Cases).
destruct(fee_name f)eqn:Fee.
+ unfold fee_name in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f.
* exact(root_fee_invocation dispatch_body en site args ev rec cap Me Geo).
* exact(root_state_fee_invocation dispatch_body en site args ev rec cap Me Geo).
+ destruct(decide(f=strlit "compute_jumpdests"))as[->|NonBitmap];[exact(Bitmap site args I Here)|].
destruct(dispatch_remaining_writer f)eqn:Remaining;[exact(Writes site f args I Here Remaining NonBitmap Active)|].
apply(protected_root_credit dispatch_body en site f args ev rec cap (proj1 Me) Active).
intros s b ls rt At Enter a InA;destruct(dispatch_reader f)eqn:Read.
* pose proof(path_code _ _ (proj1 Me) _ _ At)as C.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed s f args b ls rt C Enter Read)as No.
split;intros e v st dst;[intros value R|intro R];
pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock s)) _ st C No R)as Bad;discriminate Bad.
* destruct(decide(f=strlit "memcpy"))as[->|Different].
-- assert(Check:funding_dispatch_site site=true)by(exact(proj1(forallb_forall _ _) (proj2 funding_dispatch_plan) site I)).
assert(Copy:dispatch_copy_mark site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Check. }
apply dispatch_copy_exact in Copy;subst site;destruct Here as(_ & Eq);change(dispatch_copy_args=args)in Eq;subst args.
exact(dispatch_copy_separates_scratch start s b ls rt a M Base (reached_trans _ _ _ _ _ _ Root At) Enter
(proj1(preparation_funding_cell en ev rec a Geo Low InA))).
-- destruct(dispatch_writer_classes f Cases)as[Fee'|Data].
++ change(fee_name f=true)in Fee';congruence.
++ pose proof(dispatch_remaining_class f Data Different);congruence.
Qed.
End Qz31ae.

Module Qz31af.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaf Qz31a9 Qz31ac Qz31ae Qze6e Qz994 Qz876 Qz870 Qz873 Qz875 Qz869 Qz788 Qz7a3 Qz7a4 Qz3ba Qz79a Qz36b Qz4ac Qz37b Qz87e Qz87a Qz2ef Qz96 Qza0 Qz1e Qz15 Qzf Qz1d0 Qz489 Qz30f Qz1e3 Qz1dd Qz26 Qz45f Qz37d Qz257.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatch_body.
Lemma preparation_remaining_account f:dispatch_remaining_writer f=true ->f<>strlit "compute_jumpdests" ->List.In f account_queries.
Proof.
unfold dispatch_remaining_writer;rewrite existsb_exists;intros(g & In & E) Other;apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto.
Qed.
Theorem arena_account_funding_from_tables input ctxt s0 k depth en ev rec cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
guest_arenas depth ->reached Qz15.entry_call start depth_prepare depth ->
reached depth_prepare depth dispatch_body en ->FLOOKUP(globals depth)(strlit "cur_cont")=Some(ValWord rec) ->
separated_records ev rec [] ->scratchStart<=w2n rec ->
(forall a,List.In a(root_funding_words ev rec) ->reusable_dispatch_setters en a) ->preparation_account_invocations en ev rec cap.
Proof.
intros D start Arena Depth Body Ptr Geo Low Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(Qz45f.declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ Depth)as C.
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as Root.
destruct(reached_depth_record_order start depth (proj1 M) Depth)as(_ & actual & Current & Init).
rewrite Ptr in Current;injection Current as <-.
intros site f args I Here Class NotBitmap Active s b ls rt r t At Live Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root At))as Cs.
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Keys;exact(run_keeps_key _ _ Keys (b,set_locals ls(dec_clock s)) Cs
(allowed_callee _ _ Keys _ _ _ _ _ _ Cs Enter Active) r t Run). }
apply(root_credit_words s t ev rec cap Live (G _ (proj1 active_writer_table)) (G _ (proj2 active_writer_table))).
intros a InA;assert(Above:w2n rec<=w2n a).
{ destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof;
destruct InA as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Order:dispatch_order en a).
{ intros p u Seen Mark;pose proof(reached_trans _ _ _ _ _ _ Body Seen)as Hit.
destruct(depth_reached_order depth u (w2n rec)p C Init Hit Mark)as(fp & sp & Fp & Sp & Bound).
split;[exists fp,sp;repeat split;try assumption;lia|exact(depth_observed_arenas start depth u p M Base Depth Arena Hit Mark)]. }
exact(reusable_dispatch_setter_frame input ctxt s0 k en a (memory s a) D Root ltac:(lia) Order (Tables a InA)
site f args (preparation_remaining_account f Class NotBitmap) Here s b ls rt r t At eq_refl Enter Run Flow).
Qed.
End Qz31af.

Module Qz31b0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz31af Qz31ae Qze6e Qz988 Qz1a0 Qz15 Qzd Qzf Qz1d0 Qz30f Qz3ba Qz79a Qz37b Qz1e Qz87e Qz4af Qz26 Qz45f Qz4b0 Qz4ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition preparation_setter_layout {F}(en:state 64 F) (ev rec:word 64):Prop:=
forall a,List.In a(root_funding_words ev rec) ->reusable_dispatch_setters en a.
End Qz31b0.

Module Qz31b1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz31a9 Qz793 Qz78d Qz36b Qz4ac Qz37b Qz489 Qza1 Qz1e Qzd Qz785 Qz791 Qz790 Qz78f Qz3ba Qzf Qz1d0 Qza0 Qz2ef Qz96 Qzc4 Qz9c Qz9d Qzc0 Qz190 Qz859 Qz1dd Qz1e2 Qz12c Qzb Qz505 Qza2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem funded_depth_body {F}(en:state 64 F) ev rec msg cap:
mapped en ->separated_records ev rec [] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall site f args,depth_helper f=true ->Qz30f.calls_here site f args ->
preserves_invocation depth_prepare en(fun s=>root_credit s ev rec cap)site f args) ->
preserves_phrase depth_prepare en(fun s=>root_credit s ev rec cap)depth_prepare.
Proof.
intros M Geo Low Ev Link Ext Helpers.
refine(invariant_check_sound depth_prepare en _ (fun s t=>root_credit_frame s t ev rec cap)
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p H;apply orb_true_iff in H as[Pure|Store];[exact(pure_funding_phrase _ _ _ _ _ _ (proj1 M) Pure)|].
destruct(prepare_store_exact _ Store)as[->|[->| ->]].
+ intros s r t At Live Run Flow;pose proof(normal_store_flow _ _ _ _ _ Run Flow)as ->.
pose proof(proj2(store_keeps_bindings s t _ _ Run))as Gl.
apply(root_credit_words s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof.
refine(store_above s t _ _ _ (w2n ev+200) (path_mapped _ _ _ _ M At)
(gas_address_eval s _ ev 200 (proj1(proj1 Live))) _ Run a _).
* rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* destruct InA as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ exact(clear_root_spill_funding depth_prepare en ev rec cap Geo).
+ intros s r t At Live Run Flow;pose proof(normal_store_flow _ _ _ _ _ Run Flow)as ->.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(reservoir_message_read en s ev msg (proj1 M) Ev (scalar_frame_access en ev 112 M (proj1 Geo) ltac:(lia) eq_refl) Link At)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
pose proof(frame_slot_read s ev 72 w (proj1(proj1 Live)) (scalar_frame_access s ev 72 Ms (proj1 Geo) ltac:(lia) eq_refl) Read)as Value.
destruct(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w 48)LocalMsg) Value Run)as(_ & _ & Keep).
pose proof(proj2(store_keeps_bindings s t _ _ Run))as Gl;apply(root_credit_words s t ev rec cap Live);try(now rewrite Gl).
intros a InA;apply Keep;intro Eq;pose proof(proj1(preparation_funding_cell en ev rec a Geo Low InA))as Floor.
subst a;rewrite frame_slot_offset in Floor by(unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args H Here;apply orb_true_iff in H as[Help|Read];[exact(Helpers site f args Help Here)|].
apply bool_decide_spec in Read;subst f;intros s b ls rt r z At Fund (vs & _ & Lookup & _) Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
exact(root_credit_frame s z ev rec cap (arithmetic_read_only_sound _ (@no_reads_sound F)
(function_body guestFn_frame_state_gas_used) eq_refl (set_locals ls(dec_clock s)) z r Cs Run) Fund).
Qed.
End Qz31b1.

Module Qz31b2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz791 Qz78b Qz78d Qz37b Qz4ac Qz36b Qz37d Qz1d0 Qza0 Qz1e3 Qz1dd Qzf Qzd Qz489 Qz1e Qz30f Qz790 Qz78f Qz785 Qz7a2 Qz1e2.
Open Scope N_scope.
Section Calls.
Variable spatial:funname->bool.
Variable writer_depth:nat.
Fixpoint funding_call_check(n:nat)(f:funname):bool:=
if fee_name f then true else if leaves_active f && bounded_writers spatial writer_depth f then true else
match n with O=>false|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check pure_statement(funding_call_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64)(cap:N).
Hypothesis M:mapped start.
Hypothesis Geo:separated_records ev rec [].
Hypothesis Writers:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->spatial f=true ->
Qz1d0.entry_call s f args b ls rt ->funding_writes b(set_locals ls(dec_clock s)) ev rec.
Local Opaque evaluate guest_table guestAst.


End Calls.
End Qz31b2.

Module Qz31b3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz31a9 Qz793 Qz78d Qz36b Qz4ac Qz37b Qz489 Qza1 Qz1e Qzd Qz785 Qz791 Qz790 Qz78f Qz3ba Qzf Qz1d0 Qza0 Qz2ef Qz96 Qzc4 Qz9c Qz9d Qzc0 Qz190 Qz859 Qz1dd Qz1e2 Qz12c Qzb Qz505 Qza2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qz31ab Qz31af Qz31b0 Qz31ae Qz31b1 Qz4ac Qz255 Qz4b0 Qz792 Qz85b Qz85a Qz79a Qzd9f Qz1e Qz15 Qza0 Qz2ef Qz1e3 Qz26 Qz45f Qz4f8 Qz30f Qz87e Qz87a.
Import Qz31b2 Qz85e Qz85c Qz85d Qz79b Qz256 Qz37d Qz257 Qz488.
Definition delegation_spatial f:=delegation_data f ||bool_decide(f=strlit "acct_new") ||bool_decide(f=strlit "sk_make").
Definition delegation_byte(p:prog 64):=match p with StoreByte a e=>header_byte a e|_=>false end.
Definition delegation_leaf p:=pure_statement p||delegation_byte p||copy_mark p.
End Qz31b3.

Module Qz31b4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8 Qz209 Qz50b.
Import Qz50c Qze87 Qzde4 Qz96.
Definition root_message_amount {F}(s:state 64 F)msg:=cell_nat s msg 40<=16777216 \/gas_cell s msg 40=panSem.Word(n2w 30000000).


Import Qz5e2 Qz5dd Qz7ca Qz9d6.
Lemma route_amount_after_output {F}(start last:state 64 F)msg:mapped start ->(forall s,clock last<=clock s ->reached Qz15.entry_call start route_body s ->has_word s(strlit "msg")msg ->allocated_operand s msg /\root_message_amount s msg) ->
reached Qz15.entry_call start (plain_route(strlit "process_message"))last ->has_word last(strlit "msg")msg ->
root_message_amount last msg.
Proof.
intros M Source At Msg;destruct(recover_route _ _ _ _ _ _ ordinary_route_checked (proj1 M) At)as(entry & R & Steps).
pose proof(lexical_clock _ _ _ _ _ Steps)as Earlier.
change(follows_route(out_path++[seq_first;conditional_no])route_body entry (plain_route(strlit "process_message"))last)in Steps.
destruct(follows_app _ _ _ _ _ _ Steps)as(p & u & Prefix & Suffix).
pose proof(path_code _ _ (proj1 M) _ _ R)as C.
destruct(output_prefix_slot entry u p C Prefix)as(Slot & ->);apply ordinary_selector_state in Suffix;subst last.
assert(Name:has_word entry(strlit "msg")msg)by(unfold has_word;rewrite <-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp & fp & sp & Ptr & Ord & End & _) & Gas).
assert(Reg:allocated_region entry msg)by(exists hp,fp,sp;auto).
pose proof(output_prefix_memory entry u _ msg C Reg Prefix (msg+n2w 40)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold root_message_amount,cell_nat,gas_cell in *;now rewrite Keep.
Qed.
End Qz31b4.

Module Qz31b5.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz1e6 Qz48a Qz48b Qz9c Qz4ab Qz4ac Qz1d6 Qz2e6.
Import list.
Import Parameters.
Import Qz4ae Qz2e2 Qz373 Qzaf Qz1ee Qz15 Qz377 Qz34c Qz136.
Theorem root_open_exact_credit {F}(s t:state 64 F) parent prev msg ret:
mapped s ->guest_arenas s ->w2n msg+176<=scratchStart ->empty_word s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 0) ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\separated_records child rec [] /\root_credit t child rec (cell_nat s msg 40) /\spendable t child=cell_nat s msg 40.
Proof.
intros M Arena Range Empty Ev Cur K Msg E.
pose proof Arena as Arr;destruct Arr as(hp & fp & sp & (Hp & Fp & Sp) & Lo & High & Floor & Order & Top & Align).
assert(Gap:w2n msg+176<=w2n fp) by lia;assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt fp);lia).
destruct(gas_cell s msg 120) as[len] eqn:L;destruct(gas_cell s msg 40) as[reg] eqn:R;destruct(gas_cell s msg 48) as[bank] eqn:B.
pose proof(returned_frame_open_length s t parent msg fp sp len ret M Ev Msg Fp Sp Order (or_introl Gap) Fit L E) as Length.
destruct(heap_root_gas_layout s t parent prev msg len reg bank ret M Arena Range Ev Cur K Msg L Length R B E)
as(child & rec & -> & Ct & Kind & Et & Sep & Room & Reg & Reserve & _).
destruct(frame_open_marks_and_spill s t parent (n2w 0) msg fp sp len reg bank (ValWord child) M Empty Ev (ex_intro _ prev Cur)
K Msg Fp Sp Order (or_introl Gap) Fit L Length R B E) as(c & Eq & _ & _ & _ & Spill);injection Eq as <-.
destruct(open_returns_record s t _ (proj1 M) ltac:(exists fp,sp;repeat split;assumption) E) as(c & Eq & Record);injection Eq as <-.
exists child,rec;split;[reflexivity|split;[split;[exact Record|split;[exact Sep|intros f []]]|]].
assert(Same:spendable t child=cell_nat s msg 40)by(unfold spendable,cell_nat;rewrite Reg,Spill,R;cbn;lia).
split;[split;[exact(conj Et(conj Ct(spill_root t child rec Kind)))|lia]|exact Same].
Qed.
End Qz31b5.

Module Qz31b6.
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
Import Qz2dd Qz2da Qz2d6.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz1e6 Qz48a Qz48b Qz9c Qz4ab Qz4ac Qz1d6 Qz2e6.
Import list.
Import Parameters.
Import Qz4ae Qz2e2 Qz373 Qzaf Qz1ee Qz15 Qz377 Qz34c Qz136.
Import Qz34e Qz2c4 Qz3ba Qz6f Qzeb.
Import Qz34f.

Import Qz341 Qz340 Qz33f Qz9d Qz9c Qz11.
Import Qz505 Qz37b Qz785 Qz489 Qz483 Qz487 Qz30f.
Import Qz786 Qz4ac Qz790 Qz78f Qz37d Qz255 Qz256 Qz1e3.
Import Qz4b0 Qz4af Qz5e2 Qz5dd Qz5e1 Qz46b Qz50c Qz4b6 Qz50e Qz50f.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Qz45f Qz5dd Qz350 Qz3ba Qz34e Qz31b4 Qz31b5 Qz7ca Qz2ef Qz37b Qz787 Qz774 Qz1232 Qz352 Qz35c Qz4b0 Qz9d6.
Definition exact_regular_meter {F}(s:state 64 F) child rec gas:=
singleton_root s child rec /\spendable s child=gas /\exists n,reflected_potential 1 s=Some n /\gas+1<=n<=gas+2.
Lemma reflect_exact_root_credit {F}(s:state 64 F) ev rec gas:Qz37b.root_credit s ev rec gas ->spendable s ev=gas ->exact_regular_meter s ev rec gas.
Proof.
intros ((E & C & Chain) & Bound) Value.
assert(Tag:gas_cell s rec 16=panSem.Word(n2w 0))by(inversion Chain;subst;try assumption;match goal with H:spill_chain _ _ _ [] |- _=>inversion H end).
assert(Single:singleton_root s ev rec)by(exact(conj E(conj C Tag))).
split;[exact Single|split;[exact Value|]];rewrite(singleton_reflected_weight s ev rec Single);eexists;split;[reflexivity|].
unfold spendable in Value;unfold runnable_bit;destruct(_ && _)%bool;lia.
Qed.
Theorem prepared_meter_from_classification input ctxt s0 k s lower (fallback:Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall proc msg,lower<=clock proc ->reached Qz15.entry_call start process_body proc ->has_word proc(strlit "msg")msg ->
(message_operand proc msg /\root_message_amount proc msg) \/fallback) ->lower<=clock s ->reached Qz15.entry_call start prepared s ->
fallback \/
exists u child rec gas work,reached Qz15.entry_call start after_open_site u /\evaluate(preparation,u)=(None,s) /\
source_work statement_steps preparation u=Some work /\separated_records child rec [] /\(gas<=16777216 \/gas=30000000) /\exact_regular_meter u child rec gas /\
((exact_regular_meter s child rec gas /\work=skipped_cost) \/exists en fin ret j,
reached preparation u depth_prepare en /\exact_regular_meter en child rec gas /\evaluate(depth_prepare,en)=(Some(panSem.Return ret),fin) /\
source_work statement_steps depth_prepare en=Some j /\memory_globals s=memory_globals fin /\work=prep_base+j).
Proof.
intros D start Fund Time Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
destruct(timed_preparation_origin start s C Site)as(x & u & en & z & ret & T & Open & Enter & Body & Kind & (msg & Msg & Arg) & Same & Back & At & Prep).
destruct(timed_root_message start x msg C Open Arg)as(proc & Earlier & Process & Name & Frame).
destruct(Fund proc msg ltac:(lia) Process Name)as[(Operand & Amount)|Other].
{ right;pose proof(eq_trans Same Frame)as From.
destruct(message_operand_frame proc en msg From Operand)as(Arena & Range & Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=cell_nat en msg 40).
assert(Bound:gas<=16777216 \/gas=30000000).
{ unfold gas,cell_nat,gas_cell;rewrite Memory;destruct Amount as[Low|Fixed];[now left|right;unfold gas_cell in Fixed;now rewrite Fixed]. }
pose proof(installed_frame_words input ctxt s0 k _ _ en(strlit "evm_empty") D Enter ltac:(cbn;auto))as Empty.
destruct(installed_frame_words input ctxt s0 k _ _ en(strlit "cur_cont") D Enter ltac:(cbn;auto))as(prev & Cur).
destruct(installed_frame_words input ctxt s0 k _ _ en(strlit "ev") D Enter ltac:(cbn;auto))as(parent & Ev).
destruct(root_open_exact_credit en z parent prev msg ret (path_mapped _ _ _ _ M Enter) Arena Range Empty Ev Cur Kind Msg Body)as(child & rec & _ & Geo & Credit & Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,memory_globals v=memory_globals z ->exact_regular_meter v child rec gas).
{ intros v Eq;apply(reflect_exact_root_credit v child rec gas (root_credit_frame z v _ _ _ Eq Credit)).
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(source_work_total statement_steps preparation u)as(work & W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(normal_preparation_mapped_trace u s work (path_code _ _ C _ _ At) Prep W)as[(Eq & Price)|(e & f & v & j & _ & Eq & Eval & Grade & Final & Price & _ & R)].
- left;exact(conj(Copy s (eq_trans Eq Back)) Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e (eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
now left.
Qed.
End Qz31b6.

Module Qz31b7.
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
Import Qz2dd Qz2da Qz2d6.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz1e6 Qz48a Qz48b Qz9c Qz4ab Qz4ac Qz1d6 Qz2e6.
Import list.
Import Parameters.
Import Qz4ae Qz2e2 Qz373 Qzaf Qz1ee Qz15 Qz377 Qz34c Qz136.
Import Qz34e Qz2c4 Qz3ba Qz6f Qzeb.
Import Qz34f.

Import Qz341 Qz340 Qz33f Qz9d Qz9c Qz11.
Import Qz505 Qz37b Qz785 Qz489 Qz483 Qz487 Qz30f.
Import Qz786 Qz4ac Qz790 Qz78f Qz37d Qz255 Qz256 Qz1e3.
Import Qz4b0 Qz4af Qz5e2 Qz5dd Qz5e1 Qz46b Qz50c Qz4b6 Qz50e Qz50f.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Qz45f Qz5dd Qz350 Qz3ba Qz34e Qz31b4 Qz31b5 Qz7ca Qz2ef Qz37b Qz787 Qz774 Qz1232 Qz352 Qz35c Qz4b0 Qz9d6.
Import Qz31b6.
Import Qzda3 Qzee5 Qz348 Qz777.






Definition preparation_meter_capped {F}(cap:N)(start post:state 64 F):=
exists u child rec gas work,reached Qz15.entry_call start after_open_site u /\evaluate(preparation,u)=(None,post) /\
source_work statement_steps preparation u=Some work /\separated_records child rec [] /\(gas<=cap) /\exact_regular_meter u child rec gas /\
((exact_regular_meter post child rec gas /\work=skipped_cost) \/exists en fin ret j,
reached preparation u depth_prepare en /\exact_regular_meter en child rec gas /\evaluate(depth_prepare,en)=(Some(panSem.Return ret),fin) /\
source_work statement_steps depth_prepare en=Some j /\memory_globals post=memory_globals fin /\work=prep_base+j).
End Qz31b7.

Module Qz31b8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz31a9 Qz793 Qz78d Qz36b Qz4ac Qz37b Qz489 Qza1 Qz1e Qzd Qz785 Qz791 Qz790 Qz78f Qz3ba Qzf Qz1d0 Qza0 Qz2ef Qz96 Qzc4 Qz9c Qz9d Qzc0 Qz190 Qz859 Qz1dd Qz1e2 Qz12c Qzb Qz505 Qza2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qzaf Qz31ac Qz31ab Qz31af Qz31b0 Qz31ae Qz31b1 Qz4ac Qz255 Qz4b0 Qz792 Qz85b Qz85a Qz79a Qzd9f Qz1e Qz15 Qza0 Qz2ef Qz1e3 Qz26 Qz45f Qz4f8 Qz30f Qz87e Qz87a.
Definition delegation_funding_at {F}(en:state 64 F) ev rec cap:=
(forall site args,calls_here site(strlit "set_delegation")args ->
preserves_invocation depth_prepare en(fun s=>root_credit s ev rec cap)site(strlit "set_delegation")args) /\
(forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
Qz1d0.entry_call s(strlit "set_delegation")args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))(ev+n2w 112)%w).
End Qz31b8.

Module Qz31b9.
Import Base.
Import extra.

Import Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz362 Qz13e8 Qz37d Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qzfc5 Qz26 Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz1e Qz95b Qz2c4 Qz1ba0 Qz3ba Qz197c Qz2ef Qz7ca Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz95c Qz1d0 Qza0 Qz1930 Qz312 Qz1b3c Qz782 Qz1e3 Qzf Qz15 Qz6f Qz11ad Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz1e2 Qzc7 Qz787.
Import HostMemory.
Import Qz2faa Qz2f9a Qz209e BBCopy Qz2098 Qz2088 Qz202a Qz1f71 Qz45f Qz13e3 Qz26 Qz2f9c Qz1e Qz7ca Qz304a Qz3020 Qz3049 Qzf Qz3024 Qz15 Qz2f91 Qz2f99 Qz2fb3 Qz2fb4 Qz2fc5 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e.
Import Parameters SourceSemantics.
Import Qz301f.
Import Qz30c Qza01 Qz20e8.
Import Qz2744.
Import Qz20f6 Qz20f5 Qzd6c.
Import Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1.

Import Qz20bf.

Import Qzb.
Import Qzd77.

Import Qz206.
Import Qzfa.

Import Qz207.
Import Qz1c19 Qzfc5 Qz7cd Qz13d6.
Import Qz2083 Qz20d0 Qz1ae5 Qz120c Qzf33 Qz13e3 Qz1b2b Qz362 Qz200 Qz96 Qza0.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74.
Import Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30 Qzdff.
Import Qz2084 Qz1cb2 Qz45e Qz1ce8.
Import Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9 Qz199c Qz1928 Qz207e Qzf58 Qz2df Qz274 Qz6f Qzeb Qz70 Qz203 Qzc4 Qz1925 Qz774.
Import Qz274d Qzc46 Qz130e.
Import Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342 Qz2e78 Qz846 Qz31a4 Qz1f71.
Import Qz20b7 Qz20eb Qz20b3 Qz20b2 Qz2119.
Import Qz31a5 Qz3020 Qz304a Qz2018 Qz1feb Qz780 Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a BBCopy Qz2088 Qz208a Qzfc2 Qz1e33 Qz111c Qz13e8 Qz31a6 Qz31a7 Qz31a8.
Import Qz2fc5.
Import Qz1f79 Qz85b Qzd9f Qza1 Qz136 Qz1ef2 Qz1dda Qz1dd7 Qz1ffb Qz1dc3 Qz1dc5 Qz1dcc Qz1e3 Qz1d0 Qz30f Qz1dd Qz15 Qz1ca0 Qz1ca4 Qz1e Qzf Qzd Qz1ca7 Qz2ef Qz45f Qz26 Qz777 Qz1e2 Qz3ba Qz12c Qz85a Qz1e1e Qz1c9c.
Import Qz875 Qzaf Qz98a Qz1ffc Qz255 Qz1ca6 Qz1f78 Qz788 Qz4f8 Qz1b3f.
Import Qz2c4 Qz2e4 Qz7ca Qz9f4 Qz2003 Qz2000 Qz2007.
Import Qz1ca5 Qz1ca1.
Import Qz1b40 Qz860 Qz85f Qz12dc.
Import Qz31b3 Qz861 Qz787.
Import Qz31b2 Qz85e Qz85c Qz85d Qz79b Qz256 Qz37d Qz257 Qz488.
Import panSem.
Import Qz4ac Qz36b Qz37d Qz1d0 Qza0 Qz1e3 Qz1dd Qzf Qzd Qz489 Qz1e Qz30f Qz7a2 Qz1e2.
Import Qz85c Qz85d.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import Qz79a Qz79b Qz799.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85f Qz860 Qz85c.
Import Qz861 Qz85e Qz31b3.
Import ffi.
Import lemmas.
Import Qz2dd Qz2da Qz2d6.
Import Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz1e6 Qz48a Qz48b Qz9c Qz4ab Qz4ac Qz1d6 Qz2e6.
Import list.
Import Qz4ae Qz2e2 Qz373 Qzaf Qz1ee Qz15 Qz377 Qz34c Qz136.
Import Qz2c4 Qz6f Qzeb.
Import Qz34f.

Import Qz341 Qz340 Qz33f Qz9d Qz9c Qz11.
Import Qz505 Qz785 Qz489 Qz483 Qz487 Qz30f.
Import Qz786 Qz4ac Qz790 Qz78f Qz37d Qz255 Qz256 Qz1e3.
Import Qz4af Qz5e2 Qz5e1 Qz46b Qz50c Qz4b6 Qz50e Qz50f.
Import Qz5dd Qz350 Qz3ba Qz34e Qz31b4 Qz31b5 Qz2ef Qz37b Qz787 Qz774 Qz1232 Qz352 Qz35c Qz4b0 Qz9d6.
Import Qz31b6.
Import Qzda3 Qzee5 Qz348 Qz777.
Import Qzec0 Qzec2 Qz87a Qz87e Qz7ca Qz31b7 Qz45f.
Import Qz7d9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz31a9 Qz793 Qz78d Qz36b Qz4ac Qz37b Qz489 Qza1 Qz1e Qzd Qz785 Qz791 Qz790 Qz78f Qz3ba Qzf Qz1d0 Qza0 Qz2ef Qz96 Qzc4 Qz9c Qz9d Qzc0 Qz190 Qz859 Qz1dd Qz1e2 Qz12c Qzb Qz505 Qza2.
Import SourceSemantics.
Import Qz31ab Qz31af Qz31b0 Qz31ae Qz31b1 Qz4ac Qz255 Qz4b0 Qz792 Qz85b Qz85a Qz79a Qzd9f Qz1e Qz15 Qza0 Qz2ef Qz1e3 Qz26 Qz45f Qz4f8 Qz30f Qz87e Qz87a.
Import Qz31b8.
Import Qz31ac Qz1b41 Qzea3 Qze8f Qz7ca Qzaf.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* The delegation helpers whose writes are not already placed keep every
   word above the scratch floor. Only the fee statements touch the gas
   words, so no offset has to be excluded here. *)



Lemma quiet_delegation_words input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->scratchStart<=w2n addr ->
forall p u g xs q loc sh,reached deleg_body en p u ->calls_here p g xs ->delegation_spatial g=true ->delegation_unproved g=false ->
Qz1d0.entry_call u g xs q loc sh ->table_writes_separate q(set_locals loc(dec_clock u))addr.
Proof.
intros D start Root Floor p u g xs q loc sh Visit Call Class Un Entry.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
pose proof(reached_trans _ _ _ _ _ _ Root Visit) as All.
unfold delegation_spatial in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[More|Acct]|Sk].
- destruct(delegation_cases g More)as[Eq|[Eq|Other]];[subst g|subst g|rewrite Un in Other;discriminate Other].
+ exact(heap_table_constructor_writes start u p xs q loc sh addr M Base All Call Entry Floor).
+ exact(delegation_nibble_writes input ctxt s0 k en p u xs q loc sh addr D Root Visit Call Entry Floor).
- apply bool_decide_spec in Acct;subst g.
assert(G:global_word start(strlit "empty_trie_root")).
{ change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(account_constructor_writes start u p xs q loc sh addr M Base G All Call Entry Floor).
- apply bool_decide_spec in Sk;subst g.
destruct(reached_storage_key_range start M Base (initialized_sk_range _ _ D) p u All)as(buf & Buf & End).
destruct Entry as(vs & A & L & Tick);pose proof(path_code _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(storage_key_reached_writes (set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).

Qed.

Definition marked_writers {F} root(start:state 64 F) ev rec:=forall site s f args b ls rt,
reached root start site s ->calls_here site f args ->delegation_spatial f=true ->Qz1ca6.hash_site site f=true ->
Qz1d0.entry_call s f args b ls rt ->funding_writes b(set_locals ls(dec_clock s)) ev rec.
Definition marked_spatial f:=checked_writer_sites delegation_spatial Qz1ca6.hash_site 12 panLang.Skip f.
Fixpoint marked_funding(n:nat)(f:funname):bool:=
if fee_name f then true else if leaves_active f && marked_spatial f then true else
match n with O=>false|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check pure_statement(marked_funding k)body|None=>false end end.
Example marked_delegation_checked:invariant_check delegation_leaf (marked_funding 10) deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma marked_spatial_sound {F} root(start:state 64 F) ev rec:code start=guest_table ->marked_writers root start ev rec ->
forall site s f args b ls rt a,reached root start site s ->calls_here site f args ->marked_spatial f=true ->
Qz1d0.entry_call s f args b ls rt ->List.In a(root_funding_words ev rec) ->table_writes_separate b(set_locals ls(dec_clock s))a.
Proof.
intros C Writers site s f args b ls rt a At Here Good Enter InA.
refine(checked_writer_sites_sound delegation_spatial Qz1ca6.hash_site root start a C
(fun q u g xs p loc sh V H K Mk E=>Writers q u g xs p loc sh V H K Mk E a InA) 12 site s f args b ls rt At Here _ Enter).
unfold marked_spatial in Good;cbn[checked_writer_sites]in Good|-*;destruct(delegation_spatial f);[|exact Good].
unfold Qz1ca6.hash_site in Good|-*;destruct(bool_decide(f=strlit "keccak256"));[discriminate Good|reflexivity].
Qed.

Theorem marked_calls_sound {F} root(start:state 64 F) ev rec cap:mapped start ->separated_records ev rec [] ->marked_writers root start ev rec ->forall fuel,forall site f args,marked_funding fuel f=true ->calls_here site f args ->
preserves_invocation root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros M Geo Writers;induction fuel as[|fuel IH];intros site f args Good Here;cbn[marked_funding]in Good.
all:destruct(fee_name f)eqn:Fee.
1,3:unfold fee_name in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f;
first[exact(root_fee_invocation root start site args ev rec cap M Geo)|exact(root_state_fee_invocation root start site args ev rec cap M Geo)].
all:destruct(leaves_active f &&marked_spatial f)eqn:Space.
2:discriminate Good.
1,2:apply Bool.andb_true_iff in Space as[Active W];apply(protected_root_credit root start site f args ev rec cap (proj1 M) Active);
intros s b ls rt At Enter a InA;exact(marked_spatial_sound root start ev rec (proj1 M) Writers site s f args b ls rt a At Here W Enter InA).
destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn in Good;[|discriminate Good].
intros s b ls rt r t At Prior Enter E Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(invariant_check_sound root start _ (fun x y=>root_credit_frame x y ev rec cap) pure_statement
(marked_funding fuel) (fun p Pure=>pure_funding_phrase root start p ev rec cap (proj1 M) Pure) IH body Good)as Keep.
apply(Keep _ _ _ Inside (root_credit_frame s (set_locals ls(dec_clock s)) ev rec cap eq_refl Prior) E).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.

Theorem marked_delegation_credit {F}(start en:state 64 F) ev rec cap:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body en ->
separated_records ev rec [] ->scratchStart<=w2n rec ->
marked_writers deleg_body en ev rec ->
preserves_phrase deleg_body en(fun s=>root_credit s ev rec cap)deleg_body.
Proof.
intros M B Root Geo Low Writers;pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(invariant_check_sound deleg_body en _ (fun s t=>root_credit_frame s t ev rec cap) delegation_leaf
(marked_funding 10) _ (marked_calls_sound deleg_body en ev rec cap Me Geo Writers 10)
deleg_body marked_delegation_checked).
intros p Q;unfold delegation_leaf in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[Pure|Header]|Copy].
- exact(pure_funding_phrase _ _ _ _ _ _ (proj1 Me) Pure).
- destruct p;try discriminate Header;intros s r t At Live Run Flow.
pose proof(path_code _ _ (proj1 Me) _ _ At)as C.
apply(root_credit_words s t ev rec cap Live).
+ exact(run_keeps_key _ _ (proj1 active_writer_table) (StoreByte e e0,s) C eq_refl r t Run).
+ exact(run_keeps_key _ _ (proj2 active_writer_table) (StoreByte e e0,s) C eq_refl r t Run).
+ intros a InA;assert(Floor:=proj1(preparation_funding_cell en ev rec a Geo Low InA)).
refine(run_memory_cell (StoreByte e e0) s a C _ (StoreByte e e0,s)(reached_root _ _) eq_refl r t Run).
refine(direct_writer_footprint (fun _ _=>false) header_byte (fun _=>false) (StoreByte e e0) s a Header _ _ _).
* intros site u f args b ls rt Visit Here Bad;discriminate Bad.
* intros ad va u dst val Visit Bad;discriminate Bad.
* intros ad va u dst Visit Mark Dest;exact(reached_header_address start u ad va dst a M B Floor
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Visit)) Mark Dest).
- intros s r t At Live Run Flow.
destruct header_parents as(_ & _ & _ & _ & _ & _ & _ & Parent).
pose proof(marked_left_source _ _ _ _ _ _ Parent eq_refl (proj1 M)
(reached_trans _ _ _ _ _ _ Root At) Copy)as ->.
refine(preserves_plain_call deleg_body en _ (fun x y=>root_credit_frame x y ev rec cap) None _ _ eq_refl _ s r t At Live Run Flow).
apply(protected_root_credit deleg_body en code_copy (strlit "memcpy") copy_args ev rec cap (proj1 Me) eq_refl).
intros u b ls rt Hit Enter a InA;exact(reached_code_copy start u code_copy copy_args b ls rt a M B
(proj1(preparation_funding_cell en ev rec a Geo Low InA)) (reached_trans _ _ _ _ _ _ Root Hit) eq_refl (conj eq_refl eq_refl) Enter).
Qed.




(* timed_depth_runs with the preparation it belongs to kept in view, so the
   authorization rows at that preparation apply. *)
End Qz31b9.

Module Qz31ba.
Import Qz319d.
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
Import Qz2dd Qz2da Qz2d6.
Import Qz2ef Qz12dc Qz1ffb Qz1ca6.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz861 Qz866 Qz867 Qz868 Qz865.
Import Qz864 Qz870 Qz869 Qz873 Qz875 Qz788 Qzaf.
Import Qz4db Qz2ca Qz4a1 Qz49f Qz49e.
Import Qz876 Qz1ffb Qz1ca6 Qz777 Qz1b41 Qz31a0 Qze6e.
Import Qz2008.
Import Qz31a1.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem empty_local_root_actions input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(depth_prepare,en))) ->empty_depth_authorizations en ->root_actions_at start en.
Proof.
intros D start Setters Last Sites ev rec msg Depth Root Gap Cells Floor Ext Value EntryArena.
destruct(reached_depth_record_order start en (evaluate_decls_functions _ guestAst s0 D) Depth)as(Cursor & actual & Ptr & Init).
rewrite(proj1(proj2 Root))in Ptr;injection Ptr as <-.
assert(Raw:forall entry,reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->
Qz1d0.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->
table_writes_separate b(set_locals ls(dec_clock s))addr).
{ intros entry Deleg site s f args b ls rt Visit Here _ Enter addr Field.
apply(descendant_write_separation deleg_body entry b _ addr(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg addr D Sites Depth Deleg EntryArena(proj1 Root)
ltac:(lia) Cells Value Ext _ _ _).
- destruct Field as[->| ->];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia.
- apply(cursor_order_for start en rec _ (evaluate_decls_functions _ guestAst s0 D) Depth(proj1(proj2 Root))).
destruct Field as[->| ->];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia.
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Field as[Eq|Eq];rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);lia. }
pose proof(initialized_delegation_words input ctxt s0 k en ev rec msg D Depth Root Gap Cells Floor Ext Value Raw)as Delegate.
assert(C:code en=guest_table) by exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Depth).
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
intros site f args Helper Here;unfold depth_helper in Helper;apply orb_true_iff in Helper as[H|H];apply bool_decide_spec in H;subst f.
- apply(protected_root_tag _ _ _ _ _ _ _ C);[vm_compute;reflexivity|].
intros s b ls rt At Enter Local;exact(proj2(Delegate _ _ _ _ _ _ At Here Enter) Local).
- intros s b ls rt r t At Credit Enter Run Flow;apply single_root_credit in Credit.
pose proof(path_code _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One))) by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L) as ->.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Body:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(V:gas_cell s ev 112=panSem.Word msg).
{ apply(original_dispatch_message en s ev msg site args C Value);try assumption.
apply(authorization_message_cell en ev msg Me (proj1 Root) Cells Value Ext ltac:(lia)).
intros q u xs p loc sh Visit Call E;exact(proj1(Delegate _ _ _ _ _ _ Visit Call E)). }
assert(Offset:w2n(rec+n2w 16)%w=w2n rec+16) by(apply frame_slot_offset;pose proof(proj1 Cells);lia).
assert(Ord:dispatch_order entry(rec+n2w 16)%w).
{ intros q u Seen Mark;split.
2:{ exact(depth_observed_arenas start en u q M (declaration_base _ _ _ D) Depth EntryArena (reached_trans _ _ _ _ _ _ Body Seen) Mark). }
destruct(depth_reached_order en u (w2n rec) q C Init (reached_trans _ _ _ _ _ _ Body Seen) Mark)as(fp & sp & Fp & Sp & Bound).
exists fp,sp;repeat split;try assumption;lia. }
assert(End:lower+1<=clock t+1)by(pose proof(last_inside _ _ _ _ _ _ Body Run)as T;lia).
pose proof(dispatch_from_account_frames input ctxt s0 k entry ev msg (rec+n2w 16)%w r t D
(reached_trans _ _ _ _ _ _ Depth Body)(proj1 Credit) Cells V Ext ltac:(lia) ltac:(lia)
(bitmap_order_frames_cell entry _ _ (path_mapped _ _ _ _ Me Body) Ord) (reusable_dispatch_setter_frame input ctxt s0 k entry (rec+n2w 16)%w (memory entry(rec+n2w 16)%w) D (reached_trans _ _ _ _ _ _ Depth Body) ltac:(lia) Ord
(timed_setter_frames start entry t r (lower+1) _ Setters (reached_trans _ _ _ _ _ _ Depth Body) Run Flow End)) Run Flow) as Mem.
assert(Allowed:leaves_active(strlit "prepare_dispatch")=true) by(vm_compute;reflexivity).
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(run_keeps_key _ _ Table (dispatch_body,entry) Cs (allowed_callee _ _ Table _ _ _ _ _ _ Cs Enter Allowed) r t Run). }
apply single_root_credit;destruct Credit as(E & Cur & K);unfold singleton_root;rewrite(G _ (proj1 active_writer_table)),(G _ (proj2 active_writer_table)).
split;[exact E|split;[exact Cur|unfold gas_cell;rewrite Mem;exact K]].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13c7 Qz13c6 Qz13c4 Qz13c3 Qz3ba Qz791 Qz85a Qz85b Qz79c Qz79a Qz85e Qz79d Qz7a3 Qz7a1 Qz861 Qz860 Qz85c Qz85f Qz4f8 Qz136 Qz2e6 Qz12c Qz255 Qz37d Qz257 Qz1e Qz26 Qz45f Qz1e2 Qz1e3 Qz15 Qz1d0 Qz1dd Qz30f Qzf Qzd.
Import Qz866 Qz876 Qz994 Qz788 Qz875 Qz873 Qzaf Qz256 Qz483.
Import Qz2ef Qz96 Qz12dc Qz1ffb.
Import Qz1eea Qz777 Qz1ca6 Qz1b41 Qz31a0 Qze6e.
Import Qz2008.
Import Qz2c88.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Local Example empty_dispatch_decl:
FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem empty_local_log_outcomes input ctxt initial k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(depth_prepare,en))) ->empty_depth_authorizations en ->log_outcomes_at start en.
Proof.
intros D start Setters Last Sites ev msg a Depth Active Message Extent Record Cells Above Fresh
Arena Order cell Later Region p f args s body ls rt result z Helper Here Visit Entry Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Depth)as Me;pose proof(proj1 Me)as Code.
pose proof(path_code _ _ Code _ _ Visit)as Cs.
assert(Delegated:forall q v xs bd loc sh,reached depth_prepare en q v ->calls_here q(strlit "set_delegation")xs ->
Qz1d0.entry_call v(strlit "set_delegation")xs bd loc sh ->forall c,c=(ev+n2w 112)%w \/
(w2n a<w2n c /\fresh_log_field_region ev c) ->table_writes_separate bd(set_locals loc(dec_clock v))c).
{ intros q v xs bd loc sh At Call Enter cell' Choice.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
assert(Id:bd=deleg_body).
{ destruct Enter as(vs & _ & L & _);exact(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ At) Fn L). }
subst bd;pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Call Enter)as Deleg.
refine(empty_local_delegation_frame input ctxt initial k en _ ev msg cell' D Sites Depth Deleg Arena Active
(proj1 Record) Cells Message Extent _ _ _).
- destruct Choice as[->|[Later' _]];[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Record);lia|lia].
- destruct Order as(fp & sp & Fp & Sp & R);exists fp,sp;split;[exact Fp|split;[exact Sp|]].
destruct Choice as[->|[Later' _]];[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);
destruct Fresh as(l & data & Below & Buffer & Header & _);lia|lia].
- intros i In Bad;apply(f_equal w2n)in Bad.
destruct Choice as[Eq|[Later' [Below|Eq]]];try rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold depth_helper in Helper;apply orb_true_iff in Helper as[Name|Name];apply bool_decide_spec in Name;subst f.
- exact(run_memory_cell body(set_locals ls(dec_clock s))cell Cs
(Delegated p s args body ls rt Visit Here Entry cell(or_intror(conj Later Region)))
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs Entry)result z Run).
- pose proof Entry as(vs & Operands & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs empty_dispatch_decl Lookup)as ->.
set(inner:=set_locals ls(dec_clock s))in *.
assert(Entered:reached depth_prepare en dispatch_body inner).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_trans _ _ _ _ _ _ Depth Entered)as Root.
assert(Value:gas_cell s ev 112=panSem.Word msg).
{ apply(original_dispatch_message en s ev msg p args Code Message);try assumption.
assert(Ace:w2n a<w2n ev)by(destruct Fresh as(l & data & Space & Buffer & Header & _);lia).
apply(authorization_message_cell en ev msg Me Active Cells Message Extent ltac:(lia)).
intros q u xs bd loc sh At Called Enter;exact(Delegated q u xs bd loc sh At Called Enter
(ev+n2w 112)%w(or_introl eq_refl)). }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table)
depth_prepare en _ _ Code depth_keeps_active Visit))as Current.
assert(Cur:FLOOKUP(globals inner)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Current Active).
assert(Ord:dispatch_order inner cell).
{ intros q u At Mark.
pose proof(reached_trans _ _ _ _ _ _ Entered At)as Within.
split;[|exact(depth_observed_arenas start en u q Map (Qz45f.declaration_base _ _ _ D)Depth Arena Within Mark)].
destruct(depth_reached_order en u (w2n a) q Code Order Within Mark)
as(fp & sp & Fp & Sp & Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Watched:scratchStart<=w2n cell)by lia.
assert(Away:forall i,i<=192 ->i<>88 ->cell<>(ev+n2w i)%w).
{ destruct Region as[Below|AtLog];[exact(below_dispatch_offsets ev cell Cells Below)|].
intros i Small Diff Eq;apply(f_equal w2n)in Eq;rewrite AtLog in Eq.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
rewrite !frame_address in Eq by lia;lia. }
assert(End:lower+1<=clock z+1)by(pose proof(last_inside _ _ _ _ _ _ Entered Run)as T;lia).
exact(separated_dispatch_from_account_frames input ctxt initial k inner ev msg cell result z
D Root Cur Cells Value Extent Watched Away
(bitmap_order_frames_cell inner cell _ (path_mapped _ _ _ _ Me Entered)Ord)
(reusable_dispatch_setter_frame input ctxt initial k inner cell _ D Root Watched Ord(timed_setter_frames start inner z result (lower+1) cell Setters Root Run Flow End))Run Flow).
Qed.

Import Base.
Import extra.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz301f.
Import Qz30c Qza01 Qz20e8.
Import Qz2744.
Import Qz20f6 Qz20f5 Qzd6c.
Import Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1.

Import Qz20bf.

Import Qzb.
Import Qzd77.

Import Qz206.
Import Qzfa.

Import Qz207.
Import Qz1c19 Qzfc5 Qz7cd Qz13d6.
Import Qz2083 Qz20d0 Qz1ae5 Qz120c Qzf33 Qz13e3 Qz1b2b Qz362 Qz200 Qz96 Qza0.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74.
Import Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30 Qzdff.
Import Qz2084 Qz1cb2 Qz45e Qz1ce8.
Import Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9 Qz199c Qz1928 Qz207e Qzf58 Qz2df Qz274 Qz6f Qzeb Qz70 Qz203 Qzc4 Qz1925 Qz774.
Import Qz274d Qzc46 Qz130e.
Import Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342 Qz2e78 Qz846 Qz31a4 Qz1f71.
Import Qz20b7 Qz20eb Qz20b3 Qz20b2 Qz2119.
Import Qz31a5 Qz3020 Qz304a Qz2018 Qz1feb Qz780 Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a BBCopy Qz2088 Qz208a Qzfc2 Qz1e33 Qz111c Qz13e8 Qz31a6 Qz31a7 Qz31a8.
Import Qz2fc5.
Import Qz1f79 Qz85b Qzd9f Qza1 Qz136 Qz1ef2 Qz1dda Qz1dd7 Qz1ffb Qz1dc3 Qz1dc5 Qz1dcc Qz1e3 Qz1d0 Qz30f Qz1dd Qz15 Qz1ca0 Qz1ca4 Qz1e Qzf Qzd Qz1ca7 Qz2ef Qz45f Qz26 Qz777 Qz1e2 Qz3ba Qz12c Qz85a Qz1e1e Qz1c9c.
Import Qz875 Qzaf Qz98a Qz1ffc Qz255 Qz1ca6 Qz1f78 Qz788 Qz4f8 Qz1b3f.
Import Qz2c4 Qz2e4 Qz7ca Qz9f4 Qz2003 Qz2000 Qz2007.
Import Qz1ca5 Qz1ca1.
Import Qz1b40 Qz860 Qz85f Qz12dc.
Import Qz31b3 Qz861 Qz787.
Import Qz31b2 Qz85e Qz85c Qz85d Qz79b Qz256 Qz37d Qz257 Qz488.
Import panSem.
Import Qz4ac Qz36b Qz37d Qz1d0 Qza0 Qz1e3 Qz1dd Qzf Qzd Qz489 Qz1e Qz30f Qz7a2 Qz1e2.
Import Qz85c Qz85d.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import Qz79a Qz79b Qz799.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85f Qz860 Qz85c.
Import Qz861 Qz85e Qz31b3.
Import ffi.
Import lemmas.
Import Qz2dd Qz2da Qz2d6.
Import Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz1e6 Qz48a Qz48b Qz9c Qz4ab Qz4ac Qz1d6 Qz2e6.
Import list.
Import Qz4ae Qz2e2 Qz373 Qzaf Qz1ee Qz15 Qz377 Qz34c Qz136.
Import Qz2c4 Qz6f Qzeb.
Import Qz34f.

Import Qz341 Qz340 Qz33f Qz9d Qz9c Qz11.
Import Qz505 Qz785 Qz489 Qz483 Qz487 Qz30f.
Import Qz786 Qz4ac Qz790 Qz78f Qz37d Qz255 Qz256 Qz1e3.
Import Qz4af Qz5e2 Qz5e1 Qz46b Qz50c Qz4b6 Qz50e Qz50f.
Import Qz5dd Qz350 Qz3ba Qz34e Qz31b4 Qz31b5 Qz2ef Qz37b Qz787 Qz774 Qz1232 Qz352 Qz35c Qz4b0 Qz9d6.
Import Qz31b6.
Import Qzda3 Qzee5 Qz348 Qz777.
Import Qzec0 Qzec2 Qz87a Qz87e Qz7ca Qz31b7 Qz45f.
Import Qz7d9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz31a9 Qz793 Qz78d Qz36b Qz4ac Qz37b Qz489 Qza1 Qz1e Qzd Qz785 Qz791 Qz790 Qz78f Qz3ba Qzf Qz1d0 Qza0 Qz2ef Qz96 Qzc4 Qz9c Qz9d Qzc0 Qz190 Qz859 Qz1dd Qz1e2 Qz12c Qzb Qz505 Qza2.
Import SourceSemantics.
Import Qz31ab Qz31af Qz31b0 Qz31ae Qz31b1 Qz4ac Qz255 Qz4b0 Qz792 Qz85b Qz85a Qz79a Qzd9f Qz1e Qz15 Qza0 Qz2ef Qz1e3 Qz26 Qz45f Qz4f8 Qz30f Qz87e Qz87a.
Import Qz31b8.
Import Qz31ac Qz1b41 Qz31a0 Qzea3 Qze8f Qz7ca Qzaf.
Import Qz31b9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem empty_delegation_callee_words input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
empty_depth_authorizations en ->reached Qz15.entry_call start depth_prepare en ->
reached depth_prepare en deleg_body entry ->guest_arenas en ->active_child en ev ->scratchStart<=w2n ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
forall q u f xs b ls rt,reached deleg_body entry q u ->calls_here q f xs ->delegation_unproved f=true ->Qz1ca6.hash_site q f=true ->
Qz1d0.entry_call u f xs b ls rt ->table_writes_separate b(set_locals ls(dec_clock u))addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(delegation_requires_authorizations en entry ev msg Me Ev Cells Message Deleg)as(te & count & Te & Count & Pos).
destruct(Raw ev msg te count Ev Low (proj1 Cells) Message Ext Te Count Pos entry Deleg)as(Recipient & Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(depth_recipient_seed en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(authorization_table_inputs_sound input ctxt s0 k entry D At
(empty_authorization_source_rows_sound input ctxt s0 k entry ev D At Active Low (proj1 Cells)
(fun v V=>depth_observed_arenas start en v decode_call M (declaration_base _ _ _ D)Depth Arena
(reached_trans _ _ _ _ _ _ Deleg V)eq_refl) Seed Inputs))as Tables.
intros q u f xs b ls rt Visit Here Other Mark Enter.
destruct(decide(f=strlit "keccak256"))as[->|Diff].
- pose proof(reached_trans _ _ _ _ _ _ At Visit)as All.
assert(Matched:lookup_hash_mark q=true)by exact Mark.
pose proof(marked_left_source _ lookup_hash_call Qz1ca1.hash_tail start u q (proj1 Qz1ca1.hash_parents) eq_refl (proj1 M) All Matched)as ->.
destruct Here as[_ EqArgs];subst xs;exact(lookup_hash_writes input ctxt s0 k u b ls rt addr D All Enter High).
- exact(authorization_writer_sound input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(layout_writer_sites entry (path_code _ _ (proj1 M) _ _ At) Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.

Theorem empty_range_delegation_credit input ctxt s0 k lower en ev rec msg gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
empty_depth_authorizations en ->reached Qz15.entry_call start depth_prepare en ->lower<=clock en ->
separated_records ev rec [] ->scratchStart<=w2n rec ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
root_credit en ev rec gas ->delegation_funding_at en ev rec gas.
Proof.
intros D start U P Raw Root Cut Geo Low Link Ext Credit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof Geo as(Fr & Gap & _);pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
pose proof Credit as((Ev & Cur & _) & _).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:handler_frame_cells ev).
{ apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]. }
pose proof(timed_depth_entry_arenas start en lower M (Qz45f.declaration_base _ _ _ D) U P Root Cut)as Arena.
assert(Up:forall a,List.In a(root_funding_words ev rec) \/a=(ev+n2w 112)%w ->w2n rec<=w2n a).
{ intros a [[<-|[<-|[<-|[]]]]| ->];rewrite frame_slot_offset by lia;lia. }
assert(Body:forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
Qz1d0.entry_call s(strlit "set_delegation")args b ls rt ->
b=deleg_body /\reached depth_prepare en deleg_body(set_locals ls(dec_clock s))).
{ intros site s args b ls rt At Here Enter;pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->;split;[reflexivity|].
eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
split.
- intros site args Here s b ls rt r z At Live Enter Run Flow.
destruct(Body site s args b ls rt At Here Enter)as(-> & Inside).
set(st:=set_locals ls(dec_clock s)) in *.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Top.
refine(marked_delegation_credit start st ev rec gas M (Qz45f.declaration_base _ _ _ D) Top Geo Low _
st r z (reached_root _ _) (root_credit_frame s st ev rec gas eq_refl Live) Run _).
+ intros p u f xs q loc sh Hit Call Class Mark Entry a InA.
pose proof(Up a (or_introl InA))as Ua.
destruct(delegation_unproved f)eqn:Un.
* exact(empty_delegation_callee_words input ctxt s0 k en st ev msg a D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(cursor_order_for start en rec _ (proj1 M) Root Cur Ua) p u f xs q loc sh Hit Call Un Mark Entry).
* assert(More:f<>strlit "keccak256")by(intros ->;discriminate Un).
refine(quiet_delegation_words input ctxt s0 k st a D Top ltac:(lia) p u f xs q loc sh Hit Call Class Un Entry).
+ destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
- intros site s args b ls rt At Here Enter.
destruct(Body site s args b ls rt At Here Enter)as(-> & Inside).
pose proof(Up _ (or_intror eq_refl))as Ua.
refine(empty_local_delegation_frame input ctxt s0 k en _ ev msg (ev+n2w 112)%w D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(cursor_order_for start en rec _ (proj1 M) Root Cur Ua) _).
intros i Li Eq;apply(f_equal w2n)in Eq;cbn[List.In]in Li.
repeat(destruct Li as[<-|Li];[rewrite !frame_slot_offset in Eq by lia;lia|]);exact Li.
Qed.

(* timed_depth_runs with the preparation it belongs to kept in view, so the
   authorization rows at that preparation apply. *)
End Qz31ba.

Module Qz31bb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qzc4 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d6 Qz1d5 Qz1d1 Qza1.
Import Qz34d Qz1d4 Qz1db.
Import Qz350 Qz34e Qz34f Qz30c.
Local Opaque guest_table guestAst evaluate.
Import Lia.
Import Qz5dd.
Open Scope N_scope.
Lemma snapshot_tick {F}(v z:state 64 F):
child_run root_snapshot_bind v snapshot_before_start z ->clock z+1<=clock v.
Proof.
intros E;unfold root_snapshot_bind in E;inversion E;subst.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & Tick)end.
change(clock v-1+1<=clock v);lia.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & Tick)end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),?u)|-_=>pose proof(evaluate_clock _ _ _ _ H)as Le;
change(clock u<=clock v-1)in Le;change(clock u+1<=clock v);lia end.
Qed.
Theorem timed_snapshot_tick {F}(start x:state 64 F):code start=guest_table ->
reached Qz15.entry_call start process_launch_tail x ->exists s z,clock x+1<=clock s /\
reached Qz15.entry_call start prepared s /\evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Edge) as T1.
apply before_start_exact in Mark;subst p;unfold snapshot_before_start in Edge;inversion Edge;subst.
destruct(reached_incoming _ _ _ D1 P1 Qz15.entry_call start z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Step) as T2.
apply snapshot_bind_exact in Mark;subst p;pose proof(snapshot_tick _ _ Step)as Tick.
assert(Mem:memory_globals z=memory_globals v /\exists w,has_word z(strlit "snapshot")w).
{ unfold root_snapshot_bind in Step;inversion Step;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(shaped_one a H) as[w ->];exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n"))) eq_refl st last _ (path_code _ _ Code _ _ R) B) end. }
destruct(reached_incoming _ _ _ D2 P2 Qz15.entry_call start v root_snapshot_bind Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as T3.
apply prepared_exact in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[lia|auto].
Qed.
End Qz31bb.

Module Qz31bc.
Import Qz31ba.
Import Qz319f Qz31bb.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz789 Qz4f8 Qz78a.
Import Qz793 Qz3ba Qz9d Qz9c Qzeb.
Import Parameters.
Import Qz1e3 Qz9ea Qz9d6 Qzec1 Qzda4 Qz859 Qz5dd Qz87a Qz7ca Qz7cd Qz45f Qzaf Qz87e.
Import Qz868 Qzecf.
Import Qz34c Qz136.
Import Qz2008 Qz1b41 Qz31a0 Qz31a1.
Theorem prepared_message_root_exited input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->lower<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
exists ev rec,singleton_root x ev rec /\w2n rec+104<=w2n ev /\handler_frame_cells ev /\
frame_record ev /\scratchStart<=w2n rec.
Proof.
intros D start Prior Saved Setters Rows Low At;assert(C:code start=guest_table) by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start) by(split;[exact C|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
destruct(timed_snapshot_tick start x C At) as(s & z & Clock & Site & Store & Same & w & V).
destruct(timed_preparation_origin start s C Site) as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(timed_root_message start opening msg C Open Op) as(proc & Time & Process & Ptr & _).
pose proof(process_message_extent start proc msg lower Map (paired_earlier_constructors start lower Map Base Prior Saved) ltac:(lia) Process Ptr) as Extent.
pose proof(paired_message_arenas start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia)) as Arenas.
assert(A:guest_arenas frame) by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(installed_frame_words input ctxt s0 k Qz15.entry_call (function_body guestFn_frame_open) frame (strlit "ev") D Enter ltac:(cbn;auto)) as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call (function_body guestFn_frame_open) frame (strlit "cur_cont") D Enter ltac:(cbn;auto)) as Cur.
destruct(heap_message_record_layout frame done_ parent (n2w 0)msg ret (path_mapped _ _ _ _ Map Enter) A Extent Parent Cur Kind Msg Run)
as(ev & rec & Returned & Active & Record & Gap & Cells & Value & Floor & Away).
assert(FA:frame_arena frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(open_returns_record frame done_ ret(path_code _ _ C _ _ Enter)FA Run)
as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
destruct(frame_open_link frame done_ parent(n2w 0)msg ret Parent Cur Kind Msg Run) as(c & r & prev & _ & Ec & Rc & _ & _ & Tag & _).
rewrite Active in Ec;injection Ec as <-;rewrite Record in Rc;injection Rc as <-.
assert(Pub:singleton_root u ev rec) by(exact(singleton_root_frame done_ u ev rec OutData (conj Active(conj Record Tag)))).
assert(Mu:mapped u) by exact(path_mapped _ _ _ _ Map Path).
assert(Foot:forall en,reached preparation u depth_prepare en ->memory_globals en=memory_globals u ->
reservoir_tag_separate en ev rec /\depth_tag_actions en ev rec).
{ intros en Edge Eq;pose proof(singleton_root_frame u en ev rec Eq Pub) as Root;split.
- apply(published_message_misses_reservoir_tag en ev rec msg (path_mapped _ _ _ _ Mu Edge) Root Cells);[|exact Away].
unfold gas_cell;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value.
- assert(AtOpen:guest_arenas done_)by exact(open_preserves_arenas frame done_ _ (path_mapped _ _ _ _ Map Enter) A Run Logic.I).
assert(Entry:guest_arenas en).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd Eq:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact AtOpen. }
assert(Pu:reached Qz15.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
apply(empty_local_root_actions input ctxt s0 k en lower D Setters ltac:(pose proof(exit_inside _ _ _ _ _ _ Prep Edge);lia) (Rows u en Pu Tu Edge Eq ltac:(rewrite Prep;cbn [snd];lia)) ev rec msg);try assumption.
2:{ unfold gas_cell;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Edge]. }
pose proof(singleton_root_frame s z ev rec Same (normal_prepare_actions u s ev rec Mu Pub Gap Cells Foot Prep)) as(E & R & K).
destruct(stored_word z x _ _ _ _ (gas_address_eval z _ rec 24 R) (V:eval z(Var Local(strlit "snapshot"))=_) Store) as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store) as(_ & G);exists ev,rec;split;[|exact(conj Gap(conj Cells(conj Layout Floor)))];unfold singleton_root;rewrite G;split;[exact E|split;[exact R|]].
unfold gas_cell;rewrite Keep;[exact K|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qz31bc.

Module Qz31bd.
Import Qz31ba.
Import Qz319f Qz31bb.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz789 Qz4f8 Qz78a.
Import Qz793 Qz3ba Qz9d Qz9c Qzeb.
Import Parameters.
Import Qz1e3 Qz9ea Qz9d6 Qzec1 Qzda4 Qz859 Qz5dd Qz87a Qz7ca Qz7cd Qz45f Qzaf Qz87e.
Import Qz868 Qzecf Qz34c.
Import Qz869 Qz788 Qzc1 Qz97d Qz97a Qz13c3 Qz13c4 Qz13c5 Qz13c6 Qz12c Qz136 Qz2e6.
Import Qz13c7 Qz2008 Qz1b41 Qz31a0 Qz2c88.
Theorem prepared_ordered_logs_exited input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->
lower<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\fresh_logs_above x ev(rec+n2w 103)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(timed_snapshot_tick start x C At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(timed_preparation_origin start s C Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(timed_root_message start opening msg C Open Op)as(proc & Time & Process & Ptr & _).
pose proof(process_message_extent start proc msg lower Map
(paired_earlier_constructors start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(paired_message_arenas start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:guest_arenas frame)by(unfold guest_arenas,arena_pointers in *;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(installed_frame_words input ctxt s0 k Qz15.entry_call
(function_body guestFn_frame_open)frame (strlit "ev")D Enter ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call
(function_body guestFn_frame_open)frame (strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(heap_message_record_layout frame done_ parent(n2w 0)msg ret Mf A Extent Parent Cur Kind Msg Run)
as(ev & rec & Returned & Active & Current & Gap & Cells & Value & Floor & Away).
assert(FA:frame_arena frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(open_returns_record frame done_ ret(proj1 Mf)FA Run)as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
destruct(frame_open_places_fresh_log_buffer frame done_ parent(n2w 0)msg ret Mf Parent Cur Kind Msg Run)
as(other & linked & Other & _ & Linked & _ & _ & Logs & AddressOrder).
rewrite Returned in Other;injection Other as <-;rewrite Current in Linked;injection Linked as <-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply frame_address;lia).
assert(Above:scratchStart<=w2n a)by lia.
pose proof(open_preserves_arenas frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(frame_open_record_order frame done_ ret(proj1 Mf)Run)as(_ & cursor & Key & Order).
rewrite Current in Key;injection Key as <-.
assert(OpenedOrder:scratch_order(w2n a)(globals done_)).
{ destruct Order as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(StartLogs:fresh_logs_above done_ ev a).
{ apply(fresh_logs_separate_cell done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:fresh_logs_above u ev a).
{ apply(fresh_log_fields_memory_frame done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
assert(PrepLogs:fresh_logs_above s ev a).
{ refine(returning_preparation_keeps_fresh_logs u s ev a(proj1 Mu)Layout FromOpen _ Prep).
intros en result value Depth In Call.
assert(Dp:reached Qz15.entry_call start depth_prepare en).
{ eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Depth]. }
assert(Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd In:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact Active. }
assert(Message:gas_cell en ev 112=panSem.Word msg).
{ unfold gas_cell;rewrite(f_equal fst In:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
assert(EnLogs:fresh_logs_above en ev a).
{ apply(fresh_log_fields_memory_frame u en ev a Layout FromOpen);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
assert(EnArena:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact DoneArena).
assert(EnOrder:scratch_order(w2n a)(globals en))by(rewrite G;exact OpenedOrder).
intros cell Later Region.
pose proof(path_mapped _ _ _ _ Map Dp)as Men.
assert(Pu:reached Qz15.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
refine(depth_prepare_outcome_keeps_log_cell en result ev msg value cell Men Ev Message Cells Extent _ _
(empty_local_log_outcomes input ctxt s0 k en lower D Setters ltac:(pose proof(exit_inside _ _ _ _ _ _ Prep Depth);lia) (Rows u en Pu Tu Depth In ltac:(rewrite Prep;cbn [snd];lia)) ev msg a Dp Ev Message Extent Layout Cells Above EnLogs EnArena EnOrder cell Later Region)Call).
- lia.
- destruct Region as[Below| ->];[lia|rewrite frame_address by lia;lia].
}
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qz13c7.preparation_keeps_key_when_returning u s (strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.Qz13c7.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qz13c7.preparation_keeps_key_when_returning u s (strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.Qz13c7.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Active. }
destruct(stored_word z x (gas_addr(strlit "cur_cont")24)(Var Local(strlit "snapshot"))
(rec+n2w 24)%w w (gas_address_eval z _ rec 24 Curz)Snapshot Store)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Globals).
exists ev,rec;rewrite Globals;split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|]]]]].
assert(After:fresh_logs_above x ev a).
{ apply(fresh_log_fields_memory_frame s x ev a Layout PrepLogs);intros addr Later.
rewrite Keep.
- exact(f_equal(fun m=>m addr)(f_equal fst Same)).
- intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by lia;lia. }
exact After.
Qed.

Theorem prepared_fresh_log_outcomes_exited input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->
lower<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
fresh_logs_above x ev(rec+n2w 16)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
destruct(prepared_ordered_logs_exited input ctxt s0 k x lower D Prior Saved Setters Rows Low At)
as(ev & rec & E & C & Fr & Floor & Gap & l & data & Older & Rest).
exists ev,rec;split;[exact E|split;[exact C|exists l,data;split;[|exact Rest]]].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room.
rewrite frame_address in Older by(change(dimword 64)with 18446744073709551616;lia).
rewrite frame_address by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz31bd.

Module Qz31be.
Import Qz197.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a.
Import Qz85b Qzda2 Qzd9f.
Import Qz2bf Qz3b0 Qz554.

Import Qza27 Qzde1 Qz859.
Import Qze90 Qze8f Qzde7.

Import Qz85c Qz1b3f Qz9b0 Qz953 Qza14 Qzc7 Qzf01.
Import Lia.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma dispatch_suffix_tick {F}(en t:state 64 F)rv:
evaluate(dispatch_after_authorizations,en)=(Some(panSem.Return rv),t) ->
clock t+1<=clock en.
Proof.
change(evaluate(Seq Skip(Seq dispatch_discard depth_exit),en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en).
rewrite skip_before_eval;intro Run.
pose proof(returning_call_ticks _ _ _ _ _ _ Run)as NZ.
destruct(seq_return_after _ _ _ _ _ (fun s z w E=>no_return_sound(dispatch_discard,s)eq_refl _ _ E w eq_refl) Run)as(mid & Call & Rest).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & rt & v & u & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock u<=clock en-1)in T.
pose proof(evaluate_clock _ _ _ _ Rest)as L;change(clock t<=clock u)in L;lia.
Qed.

Lemma auth_without_return:no_return depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delegation_exit_tick {F}(en fin entry:state 64 F)rv:
code en=guest_table ->evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) ->
reached depth_prepare en deleg_body entry ->
clock fin+1<=clock(snd(evaluate(deleg_body,entry))).
Proof.
intros C Run At.
destruct delegation_body_cut as(Closed & Init & End).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init End At)as(site & x & Call & R & Sub).
rewrite depth_message_origin in R,Run;rewrite skip_before_eval in Run.
destruct(reach_first _ _ _ _ R)as[(<- & _)|(a & u & Edge & Tail)];[discriminate Call|];inversion Edge;subst.
- rewrite(excluded_reach _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail)in Call;discriminate.
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & v & E & Path)];[discriminate Call|].
unfold depth_message_decl in E,Run;inversion E;subst.
destruct(finished_decl false _ _ _ _ _ _ _ Run)as(val1 & z1 & Read1 & Body1 & ->).
match goal with H:eval en _=Some _ |- _=>rewrite H in Read1;injection Read1 as <- end.
rewrite depth_environment_shape in Path,Body1.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(q & v & Step & More)];[discriminate Call|];inversion Step;subst.
destruct(finished_decl false _ _ _ _ _ _ _ Body1)as(val2 & z2 & Read2 & Body2 & ->).
match goal with H:eval (set_var _ _ _) _=Some _ |- _=>rewrite H in Read2;injection Read2 as <- end.
destruct(reach_first _ _ _ _ More)as[(<- & _)|(q & v & Step' & Rest)];[discriminate Call|];inversion Step';subst.
+ destruct(seq_return_after _ _ _ _ _ (fun s z w E=>no_return_sound(depth_authorizations,s)auth_without_return _ _ E w eq_refl) Body2)as(after & Auth & Suffix).
pose proof(dispatch_suffix_tick _ _ _ Suffix)as Tick.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Rest Sub))as B.
rewrite Auth in B;exact(N.le_trans _ _ _ Tick B).
+ assert(Code:code v=guest_table)by(match goal with H:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end).
pose proof(excluded_reach _ _ nested_delegation_excluded _ _ _ _ Code dispatch_suffix_excludes Rest)as No;rewrite No in Call;discriminate Call.
Qed.
End Qz31be.

Module Qz31bf.
Import Qz3192 Qz3199.
Import Qz319d.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f78 Qz1f79 Qz85b Qz257 Qz37d Qzd9f Qza1 Qz136 Qz4f8 Qz1ef2 Qz1dda Qz1dd7 Qz1ffb Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz1e3 Qz1d0 Qz30f Qz1dd Qz15 Qz861 Qz12dc Qz1ca0 Qz1ca4 Qz1e Qzf Qzd Qz1ca7 Qz2ef Qz45f Qz26 Qz777 Qz1e2 Qz3ba Qz12c Qz85a Qz1e1e Qz1c9c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz875 Qzaf Qz98a Qz1ffc Qz255 Qz1ca6 Qz1b40 Qz1f78 Qz788 Qz4f8 Qz861 Qz85f Qz860 Qz1b3f.
Import Qz2c4 Qz2e4 Qz7ca Qz9f4 Qz2003 Qz2000 Qz2007.
Import Qz2008 Qz319e Qz31be Qz3190 Qza14 Qz318f.
Open Scope N_scope.
Definition return_authorizations {F}(start:state 64 F)lower:=forall prep en,
reached Qz15.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
empty_depth_authorizations en.

Theorem catalog_return_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
ready_timed_writer_sites start(lower+1) ->return_authorizations start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same (rv & fin & Result & Cut) ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(delegation_exit_tick en fin entry rv
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ At Step)) Result Visit)as Bound.
assert(ClockEnd:lower+1<=clock fin+1)by lia.
destruct(ready_timed_at_zero entry(ready_writers_above_exit entry (lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat & Gate & J & Dt & W).
exact(empty_delegation_catalog_rows input ctxt s0 k entry D (reached_trans _ _ _ _ _ _ At ToEntry) Cat Gate J Dt W). }
exact(prepared_positive_recipient input ctxt s0 k prep en lower ev msg te count D U P
(catalog_open_recipients start (lower+1) M (declaration_base _ _ _ D) U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End Qz31bf.

Module Qz31c0.
Import Qz3192 Qz3199.
Import Qz30c.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f78 Qz1f79 Qz85b Qz257 Qz37d Qzd9f Qza1 Qz136 Qz4f8 Qz1ef2 Qz1dda Qz1dd7 Qz1ffb Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz1e3 Qz1d0 Qz30f Qz1dd Qz15 Qz861 Qz12dc Qz1ca0 Qz1ca4 Qz1e Qzf Qzd Qz1ca7 Qz2ef Qz45f Qz26 Qz777 Qz1e2 Qz3ba Qz12c Qz85a Qz1e1e Qz1c9c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz875 Qzaf Qz98a Qz1ffc Qz255 Qz1ca6 Qz1b40 Qz1f78 Qz788 Qz4f8 Qz861 Qz85f Qz860 Qz1b3f.
Import Qz2c4 Qz2e4 Qz7ca Qz9f4 Qz2003 Qz2000 Qz2007.
Import Qz2008 Qz319e Qz31be Qz3190 Qza14 Qz318f.
Open Scope N_scope.
Import Qz31bf Qz319f.
(* A return of the depth helper suffices for individual fields. For caught
   exceptions the whole preparation has to complete before the snapshot. *)
Definition completed_authorizations {F}(start:state 64 F) lower:=
exited_authorizations start lower /\return_authorizations start lower.

Lemma completed_authorizations_up {F}(start:state 64 F) low high:
low<=high ->completed_authorizations start low ->completed_authorizations start high.
Proof.
intros Le (Exit & Ret);split.
- intros prep en At Time Step Same E;exact(Exit prep en At ltac:(lia) Step Same ltac:(lia)).
- intros prep en At Time Step Same (rv & fin & Done & Last).
exact(Ret prep en At ltac:(lia) Step Same (ex_intro _ rv(ex_intro _ fin(conj Done (N.le_trans _ _ _ Le Last))))).
Qed.
Theorem catalog_completed_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
ready_timed_writer_sites start(lower+1) ->completed_authorizations start lower.
Proof.
intros D start U P Cat Create Sites.
exact(conj(catalog_exited_authorizations input ctxt s0 k lower D U P Cat Create Sites)
(catalog_return_authorizations input ctxt s0 k lower D U P Cat Create Sites)).
Qed.

(* Beyond the initial clock no preparation can satisfy the entry cut. *)
Theorem guarded_completed_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
(lower<=clock start ->ready_timed_writer_sites start(lower+1)) ->completed_authorizations start lower.
Proof.
intros D start U P Cat Create Sites.
destruct(N.le_gt_cases lower (clock start))as[InRange|Past].
- exact(catalog_completed_authorizations input ctxt s0 k lower D U P Cat Create (Sites InRange)).
- split;intros prep en At Time;pose proof(path_clock_bound _ _ _ _ At);lia.
Qed.
End Qz31c0.

Module Qz31c1.
Import Qz319d.
Import Qz2008.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz793 Qz483 Qz859 Qz85b Qz78f Qz505 Qza1 Qza2 Qz3ba Qz791 Qz785 Qz489 Qz864 Qz487 Qz4f8 Qz136 Qz2e6 Qz9c Qz9d Qzc4 Qz12c Qzb Qz37d Qz257 Qz1d0 Qz30f Qz1dd Qz2ef Qz1e Qz256 Qz15 Qzf Qzd Qz255 Qzc0 Qz190 Qz1e2.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qz13c6 Qzd9f Qzef8 Qz4c7 Qz78d Qz36b Qz26 Qz1e3 Qz30c Qz7ca Qzaf Qz95b.

Import Qz2c4 Qz79a Qz1b3d Qz1b34 Qz197c Qz1b3c Qz1b3e Qz1b40 Qz11fa Qz9f5 Qz1b41 Qz31a0 Qze6e Qz876 Qz85b Qz85a Qz85c Qz853 Qz870 Qz4f8 Qzec0 Qz1d0 Qz30f Qz791 Qz96 Qz45f Qzef7 Qz487 Qza1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ca6 Qz9f5 Qz1b40 Qz1b3d Qz861 Qz12dc Qz1b41 Qz31a0 Qz136 Qz1fea Qz15 Qz1e Qzd Qzf Qz1d0 Qz96 Qz45f Qz26 Qzb Qz12c Qz1e3 Qza0 Qz375 Qz791 Qz79a Qz85a Qz85e Qz85d Qz85c Qz858 Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz30f Qz7a4 Qz789 Qz1b3c Qz1c84 Qz13cc Qz1c85 Qz7ca Qz2c4 Qz3ba Qz255 Qza1 Qz1dd Qz85b Qz85f Qz860 Qz257 Qz37d Qz1c83 Qz1c73.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9f5 Qz1b40 Qz1b3d Qz861 Qz1b41 Qz31a0 Qz136 Qz1fea Qz15 Qz1e Qzd Qzf Qz1d0 Qz45f Qz26 Qzb Qz12c Qz1e3 Qza0 Qz375 Qz791 Qz79a Qz85a Qz85e Qz85d Qz85c Qz858 Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz30f Qz7a4 Qz789 Qz1b3c Qz1c84 Qz13cc Qz1c85 Qz7ca Qz2c4 Qz3ba Qz255 Qza1 Qz1dd Qz85b Qz85f Qz860 Qz257 Qz37d Qz1c83 Qz1c73.
Import Qz2ef Qz96 Qz12dc Qz1ffb Qz1ca6.
Open Scope N_scope.
Import Qz1feb Qz1ffb.
Import Qz796 Qzed Qzec0 Qzd9f Qz9eb Qz86f Qz9f5 Qz875 Qzaf Qza01 Qz136 Qz1f79 Qz876 Qz2d0 Qz4f8 Qz13c7 Qz9f4.
Example opening_arena_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))frame_open_body=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz1feb Qz2018 Qz31bf.
Definition return_depth_field_authorizations {F}(field:word 64->word 64->Prop)(start:state 64 F) lower:=forall prep en ev rec msg,
reached Qz15.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall a,a=(ev+n2w 112)%w \/field ev a ->authorization_word_sites en msg a).

Definition return_depth_operand_authorizations {F}:=@return_depth_field_authorizations F operand_stack_field.
Definition return_depth_buffer_authorizations {F}:=@return_depth_field_authorizations F buffer_header_field.

Theorem return_guarded_depth_fields input ctxt s0 k lower (field:word 64->word 64->Prop):
(forall ev a,field ev a ->prepared_layout_field ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations field start lower ->
forall s en fin ev rec v,
reached Qz15.entry_call start preparation s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation s depth_prepare en ->memory_globals en=memory_globals s ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
forall a,field ev a ->memory fin a=memory en a.
Proof.
intros Class D start U P Setters Sites prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(path_clock_bound _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Cut))) V Ext)as Auth.
assert(Init:Qzef7.word_locals start).
{ change(Qzef7.word_locals s0);eapply declarations_keep_word_locals;[exact D|apply wl_empty]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(prepared_layout_offset _ _ (Class ev a Field))as(i & Fits & ->);rewrite frame_slot_offset by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i [48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(prepared_layout_offset _ _ (Class ev a Field))as(i & Fits & ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz1d0.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
table_writes_separate b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(initialized_delegation_word input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite frame_slot_offset by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(depth_prepare_layout_field en fin ev msg v a Me A V Cells Fr Ext (Class ev a Field));[| |exact Run].
- intros p x At;exact(proj1(reached_word_locals Qz15.entry_call start p x (proj1 M) eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold depth_helper in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+ exact(run_memory_cell body(set_locals ls(dec_clock x))a (path_code _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qz256.checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ At)Enter)r z Body).
+ pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in *.
assert(R:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:gas_cell x ev 112=panSem.Word msg).
{ apply(original_dispatch_message en x ev msg site args C V);try assumption.
apply(authorization_message_cell en ev msg Me A Cells V Ext (proj1 Fr)).
intros; eapply Delegate;try eassumption;now left. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
pose proof(opened_record_order_at_dispatch start prep en entry lower ev rec a M (declaration_base _ _ _ D) U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(finished_inside _ _ _ _ _ _ _ _ Run R Body);lia).
exact(dispatch_exact_offsets_from_accounts input ctxt s0 k entry ev msg a r z D Global (eq_trans G A) Cells Msg Ext Floor Away
(bitmap_order_frames_cell entry a _ (path_mapped _ _ _ _ Me R) Ord)
(reusable_dispatch_setter_frame input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r (lower+1) a Setters Global Body Good End))Body Good).
Qed.

Theorem return_guarded_depth_operands input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_operand_authorizations start lower ->depth_operand_fields start lower.
Proof. exact(return_guarded_depth_fields input ctxt s0 k lower operand_stack_field (fun ev a H=>or_introl H)). Qed.
Definition return_preparation_field_sites {F}(start:state 64 F) lower:=forall prep en ev rec msg,
reached Qz15.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
forall a,a=(ev+n2w 112)%w \/prepared_layout_field ev a ->nonhash_preparation_sites en msg a.

Theorem return_preparation_field_authorizations input ctxt s0 k lower field:
(forall ev a,field ev a ->prepared_layout_field ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
return_preparation_field_sites start lower ->return_depth_field_authorizations field start lower.
Proof.
intros Class D start Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Choice.
assert(Field:addr=(ev+n2w 112)%w \/prepared_layout_field ev addr)by(destruct Choice;[now left|right;now apply Class]).
pose proof(Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field)as Raw.
intros te count T Cnt Pos entry InDeleg site s f args b ls rt Site Call Sel Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Hit InDeleg)as At.
destruct Layout as((Lo & Hi & Al) & Ev & _).
assert(Off:exists i,List.In i [112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|].
destruct(prepared_layout_offset _ _ F)as(i & I & E);exists i;split;[now right|exact E]. }
destruct Off as(i & Off & Eq).
change(w2n ev+280<=2965299200)in Hi.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:scratchStart<=w2n addr)by(rewrite Eq,frame_slot_offset by(cbn in Off;intuition lia);lia).
apply(descendant_write_separation deleg_body entry b (set_locals ls(dec_clock s)) addr
(entry_reached _ _ _ _ _ _ _ _ _ Site Call Enter)).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (path_code _ _ (proj1 M) _ _ Hit) depth_keeps_active InDeleg))as G.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals en=globals prep)).
refine(delegation_nonhash_footprint input ctxt s0 k entry ev addr D At (eq_trans G Active) High _ _).
- intros j J Bad;rewrite Eq in Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(cbn in Off,J;intuition lia).
cbn in Off,J;intuition lia.
- intros q u g xs body loc sh Visit Here SelG Diff E;destruct(delegation_cases g SelG)as[->|[->|Other]].
+ exact(heap_table_constructor_writes start u q xs body loc sh addr M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit) Here E High).
+ exact(delegation_nibble_writes input ctxt s0 k entry q u xs body loc sh addr D At Visit Here E High).
+ exact(Raw te count T Cnt Pos entry InDeleg q u g xs body loc sh Visit Here Other Diff E).
Qed.
Theorem return_prepared_authorization_fields input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
return_authorizations start lower ->return_preparation_field_sites start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Diff Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:active_child en ev)by(unfold active_child;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_ & Hi & _);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:handler_frame_cells ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite <-(proj2 Me);
exact(frame_record_slot_domain en ev Me Record i ltac:(lia) Align)]. }
assert(Off:exists i,List.In i [112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|];destruct(prepared_layout_offset _ _ F)as(i & I & E);exists i;split;[now right|exact E]. }
destruct Off as(i & Off & ->).
apply(descendant_write_separation deleg_body entry b _ _ (entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg _ D (Raw prep en Root Time Depth Same Exit) At Deleg
(preparation_depth_arenas start prep en lower M (declaration_base _ _ _ D) U P Root Time Same)
Active (proj1 Record) Cells Msg Ext _ _ _).
- rewrite frame_slot_offset by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(cursor_order_for start en rec _ (proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite frame_slot_offset by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End Qz31c1.

Module Qz31c2.
Import Qz31bf Qz319d Qz31c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4f8 Qz85c Qz1ffb Qz45f Qz12dc Qz96 Qzd9f Qz26 Qz1e Qz2ef Qz7ca Qz1f79 Qz2018 Qz2008 Qz1e3 Qzf Qz1ca6 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem return_receipt_packet_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
return_authorizations start lower ->return_depth_field_authorizations (fun ev a=>a=(ev+n2w 136)%w) start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:active_child en ev)by(unfold active_child;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_ & Hi & _);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:handler_frame_cells ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite <-(proj2 Me);
exact(frame_record_slot_domain en ev Me Record i ltac:(lia) Align)]. }
assert(Off:exists i,List.In i [112;136] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|Eq];[exists 112|exists 136];split;cbn;auto. }
destruct Off as(i & Off & ->).
apply(descendant_write_separation deleg_body entry b _ _ (entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg _ D (Raw prep en Root Time Depth Same Exit) At Deleg
(preparation_depth_arenas start prep en lower M (declaration_base _ _ _ D) U P Root Time Same)
Active (proj1 Record) Cells Msg Ext _ _ _).
- rewrite frame_slot_offset by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(cursor_order_for start en rec _ (proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite frame_slot_offset by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End Qz31c2.

Module Qz31c3.
Import Qz31bf Qz319d Qz31c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz793 Qz483 Qz859 Qz85b Qz78f Qz505 Qza1 Qza2 Qz3ba Qz791 Qz785 Qz489 Qz864 Qz487 Qz4f8 Qz136 Qz2e6 Qz9c Qz9d Qzc4 Qz12c Qzb Qz37d Qz257 Qz1d0 Qz30f Qz1dd Qz2ef Qz1e Qz256 Qz15 Qzf Qzd Qz255 Qzc0 Qz190 Qz1e2.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qz13c6 Qzd9f Qzef8 Qz4c7 Qz78d Qz36b Qz26 Qz1e3 Qz30c Qz7ca Qzaf Qz95b.

Import Qz2c4 Qz79a Qz1b3d Qz1b34 Qz197c Qz1b3c Qz1b3e Qz1b40 Qz11fa Qz9f5 Qz1b41 Qz31a0 Qze6e Qz876 Qz85b Qz85a Qz85c Qz853 Qz870 Qz4f8 Qzec0 Qz1d0 Qz30f Qz791 Qz96 Qz45f Qzef7 Qz487 Qza1.


(* The depth_prepare helper calls keep the deletion handle ev+136 (callback of depth_prepare_outcome_keeps_log_cell). *)
Theorem return_depth_handle_outcome input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
forall prep en ev rec,
reached Qz15.entry_call start preparation prep ->lower<=clock prep ->active_child prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
depth_prepare_outcome_cells en(ev+n2w 136)%w.
Proof.
intros D start U P Setters Sites prep en ev rec Site Time Ev Cur Fr Gap Inside Same Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same Exit V Ext)as Auth.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
set(a:=(ev+n2w 136)%w).
assert(Ha:w2n a=w2n ev+136)by(unfold a;rewrite frame_slot_offset by lia;reflexivity).
assert(Away:forall i,List.In i [48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;rewrite Ha,frame_slot_offset in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz1d0.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
table_writes_separate b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(initialized_delegation_word input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite frame_slot_offset by lia|rewrite Ha];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold depth_helper in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
- exact(run_memory_cell body(set_locals ls(dec_clock x))a (path_code _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qz256.checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ At)Enter)r z Body).
- pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in *.
assert(R:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:gas_cell x ev 112=panSem.Word msg).
{ apply(original_dispatch_message en x ev msg site args C V);try assumption.
apply(authorization_message_cell en ev msg Me A Cells V Ext (proj1 Fr)).
intros; eapply Delegate;try eassumption;now left. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
pose proof(opened_record_order_at_dispatch start prep en entry lower ev rec a M (declaration_base _ _ _ D) U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(destruct Exit as(rv & fin & Run & Cut);pose proof(finished_inside _ _ _ _ _ _ _ _ Run R Body);lia).
exact(dispatch_exact_offsets_from_accounts input ctxt s0 k entry ev msg a r z D Global (eq_trans G A) Cells Msg Ext Floor Away
(bitmap_order_frames_cell entry a _ (path_mapped _ _ _ _ Me R) Ord)
(reusable_dispatch_setter_frame input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r (lower+1) a Setters Global Body Good End))Body Good).
Qed.
End Qz31c3.

Module Qz31c4.
Import Qz31bf Qz319d Qz31c1 Qz31c3 Qz31ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b29 Qz12c Qzd Qz4f8 Qz788 Qz13c6 Qz2e6 Qz45f Qz248 Qz37d Qz13c3 Qz96 Qz2d0 Qz136 Qz13c4 Qz1b20 Qzd9f Qz26 Qz30a Qz306 Qzec1 Qz1b31 Qz377 Qz1e Qz95b Qz2c4 Qz9ea Qz5dd Qz3ba Qz1c60 Qz97d Qz869 Qz197c Qz5d8 Qz1b17 Qz2ef Qz7ca Qz9d6 Qzeb Qz633 Qz36b Qzec0 Qz1ba6 Qz2008 Qz2c88 Qz1ba5 Qz1b41 Qz31a0 Qz1d0 Qza1 Qz1857 Qzecf Qz312 Qz1b3c Qz2e4 Qz34c Qz1cf1 Qz1e3 Qzf Qz15 Qz6f Qz13c7 Qzaf.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Local Example prepare_heap_checks:check_marks [] depth_prepare=true /\writes_other_heap depth_prepare=true /\
excludes_site mem_init_mark after_memory_init depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* depth_prepare keeps the full packet of the opened frame whose owned cells are the handles or log-field cells above the cut. *)
Theorem return_receipt_prepare_keeps_packet input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
return_authorizations start lower ->
forall prep en fin ev rec cut v,
reached Qz15.entry_call start preparation prep ->lower<=clock prep ->active_child prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->fresh_logs_above en ev cut ->guest_arenas en ->scratch_order(w2n cut)(globals en) ->
full_packet en ev rec ->
(forall a,owned_packet_cell en ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a /\w2n a<w2n ev)) ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->full_packet fin ev rec /\(forall a,owned_packet_cell fin ev a ->owned_packet_cell en ev a) /\
memory fin(ev+n2w 88)%w=memory en(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep en fin ev rec cut v Site Time Ev Cur Fr Gap Inside Same Low Below Fresh Arena Order Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(return_depth_handle_outcome input ctxt s0 k lower D U P Setters Auth136 prep en ev rec Site Time Ev Cur Fr Gap Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Exit))))as Out136.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(mapped_preserved _ _ _ _ Run Me)as Mf.
assert(Keep:forall a,owned_packet_cell en ev a ->memory fin a=memory en a).
{ intros a O.
assert(Cell:scratchStart<=w2n a /\w2n a<w2n ev+192 /\depth_prepare_outcome_cells en a).
{ destruct(Where a O)as[->|[->|(Hi & Lo)]].
- rewrite frame_slot_offset by lia;split;[lia|split;[lia|]].
apply(empty_local_log_outcomes input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Exit)))) ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order);[rewrite frame_slot_offset by lia;lia|right;reflexivity].
- rewrite frame_slot_offset by lia;split;[lia|split;[lia|exact Out136]].
- split;[lia|split;[lia|]].
exact(empty_local_log_outcomes input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Exit)))) ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order a Hi(or_introl Lo)). }
destruct Cell as(Sc & Bl & Calls).
exact(depth_prepare_outcome_keeps_log_cell en fin ev msg v a Me A V Cells Ext Sc Bl Calls Run). }
assert(O88:owned_packet_cell en ev(ev+n2w 88)%w)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & P136 & _);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[intros a O;exact(owned_cell_transfer en fin ev rec a Pk Keep O)|exact(Keep _ O88)]].
apply(full_packet_frame en fin ev rec Pk(mapped_addrs en fin Me Mf));[|exact Keep].
intros low L;destruct prepare_heap_checks as(Marks & Pure & No).
exact(resuming_marked_heap_floor depth_prepare en fin low _ C Marks Pure No L Run I).
Qed.

(* The whole preparation block keeps the opened frame's full packet (it writes only through depth_prepare). *)
Theorem return_receipt_preparation_keeps_packet input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
return_authorizations start lower ->
forall prep s ev rec cut,
reached Qz15.entry_call start preparation prep ->lower<=clock prep ->active_child prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->
(forall en,reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
fresh_logs_above en ev cut /\guest_arenas en /\scratch_order(w2n cut)(globals en)) ->
full_packet prep ev rec ->
(forall a,owned_packet_cell prep ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a /\w2n a<w2n ev)) ->
evaluate(preparation,prep)=(None,s) ->lower<=clock s ->full_packet s ev rec /\(forall a,owned_packet_cell s ev a ->owned_packet_cell prep ev a) /\
memory s(ev+n2w 88)%w=memory prep(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep s ev rec cut Site Time Ev Cur Fr Gap Low Below Hyp Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
pose proof(mapped_preserved _ _ _ _ Run Mp)as Ms.
destruct(Qzeb.source_work_total statement_steps preparation prep)as(cost & Work).
destruct(normal_preparation_mapped_trace prep s cost(proj1 Mp)Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & Dom & Visit)].
- destruct(packet_mg_transfer prep s ev rec Same Mp Ms Pk)as(A & B);split;[exact A|split;[exact B|exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Same))]].
- assert(Men:mapped en)by(split;[exact Ce|rewrite Dom;exact(proj2 Mp)]).
destruct(packet_mg_transfer prep en ev rec In Mp Men Pk)as(Pen & Oen).
destruct(Hyp en Visit In)as(Fresh & Arena & Order).
destruct(return_receipt_prepare_keeps_packet input ctxt s0 k lower D U P Setters Auth136 Rows prep en z ev rec cut value
Site Time Ev Cur Fr Gap Visit In Low Below Fresh Arena Order Pen(fun a A=>Where a(Oen a A))Call ltac:(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Call);lia))as(Pz & Oz & Kz).
pose proof(mapped_preserved _ _ _ _ Call Men)as Mz.
destruct(packet_mg_transfer z s ev rec Out Mz Ms Pz)as(Ps & Os).
split;[exact Ps|split;[intros a A;exact(Oen a(Oz a(Os a A)))|]].
rewrite(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Out:memory s=memory z)),Kz;exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst In:memory en=memory prep)).
Qed.

(* The root launch tail carries the opened frame's full packet, its placement, and the log handle. *)
Theorem return_receipt_launch_tail_packet input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
return_authorizations start lower ->depth_operand_fields start lower ->
lower+1<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
exists ev rec l,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\full_packet x ev rec /\
(forall a,owned_packet_cell x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n ev)) /\
bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l.
Proof.
intros D start U P Setters Auth136 Rows OpF Low At.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(timed_snapshot start x C At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(timed_preparation_origin start s C Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(timed_root_message start opening msg C Open Op)as(proc & Time & Process & Ptr & _).
pose proof(process_message_extent start proc msg(lower+1)Map
(paired_earlier_constructors start(lower+1)Map Base U P)ltac:(lia)Process Ptr)as Extent.
pose proof(paired_message_arenas start opening root_open(lower+1)Map Base U P eq_refl Open ltac:(lia))as Arenas.
assert(A:guest_arenas frame)by(unfold guest_arenas,arena_pointers in *;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(installed_frame_words input ctxt s0 k Qz15.entry_call
(function_body guestFn_frame_open)frame (strlit "ev")D Enter ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call
(function_body guestFn_frame_open)frame (strlit "cur_cont")D Enter ltac:(cbn;auto))as Prev.
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call
(function_body guestFn_frame_open)frame (strlit "evm_empty")D Enter ltac:(cbn;auto))as EmptyFrame.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(heap_message_record_layout frame done_ parent(n2w 0)msg ret Mf A Extent Parent Prev Kind Msg Run)
as(ev & rec & Returned & Active & Current & Gap & Cells & Value & Floor & Away).
assert(FA:frame_arena frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(open_returns_record frame done_ ret(proj1 Mf)FA Run)as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply frame_address;lia).
assert(Above:scratchStart<=w2n a)by lia.
assert(Below:w2n a<w2n ev)by lia.
pose proof(open_preserves_arenas frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(frame_open_record_order frame done_ ret(proj1 Mf)Run)as(_ & cursor & Key & Order).
rewrite Current in Key;injection Key as <-.
assert(OpenedOrder:scratch_order(w2n a)(globals done_)).
{ destruct Order as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(frame_open_places_fresh_log_buffer frame done_ parent(n2w 0)msg ret Mf Parent Prev Kind Msg Run)
as(other & linked & Other & _ & Linked & _ & _ & Logs & AddressOrder).
rewrite Returned in Other;injection Other as <-;rewrite Current in Linked;injection Linked as <-.
assert(StartLogs:fresh_logs_above done_ ev a).
{ apply(fresh_logs_separate_cell done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:fresh_logs_above u ev a).
{ apply(fresh_log_fields_memory_frame done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
pose proof(mapped_preserved _ _ _ _ Run Mf)as Md.
assert(EmptyDone:empty_word done_).
{ pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call _ u(strlit "evm_empty")D Path ltac:(cbn;auto))as(e & Ee).
exists e;rewrite <-(f_equal snd OutData:globals u=globals done_);exact Ee. }
destruct(installed_full_packet input ctxt s0 k frame done_ (n2w 0) msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child & rec' & Ret' & Cur' & _ & Full).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
pose proof(Full ltac:(destruct Layout as(_ & Roof & _);lia))as Pd.
destruct(frame_open_where input ctxt s0 k frame done_ (n2w 0) msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child & rec' & Ret' & Cur' & Where).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
destruct(frame_open_placement frame done_ parent(n2w 0)msg ret Mf EmptyFrame Parent Prev Kind Msg Run)
as(child & rec' & l & Ret' & Cur' & L88 & Pl).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
destruct(packet_mg_transfer done_ u ev rec OutData Md Mu Pd)as(Pu & Ou).
assert(Gu:globals u=globals done_)by exact(f_equal snd OutData).
assert(SiteU:reached Qz15.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(ActU:active_child u ev)by(unfold active_child;rewrite Gu;exact Active).
assert(CurU:FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gu;exact Current).
assert(Hyp:forall en,reached preparation u depth_prepare en ->memory_globals en=memory_globals u ->
fresh_logs_above en ev a /\guest_arenas en /\scratch_order(w2n a)(globals en)).
{ intros en Depth In.
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
split;[|split;[unfold guest_arenas,arena_pointers in *;rewrite G;exact DoneArena|rewrite G;exact OpenedOrder]].
apply(fresh_log_fields_memory_frame u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(WhereU:forall c,owned_packet_cell u ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n a<w2n c /\w2n c<w2n ev)).
{ intros c O;destruct(Where c(Ou c O))as[E|[E|(Lo & Hi)]];[left;exact E|right;left;exact E|right;right;lia]. }
destruct(return_receipt_preparation_keeps_packet input ctxt s0 k lower D U P Setters Auth136 Rows u s ev rec a SiteU ltac:(lia) ActU CurU Layout Gap
Above Below Hyp Pu WhereU Prep ltac:(lia))as(Ps & Os & K88s).
assert(Ops:forall j,(j=8 \/j=232) ->memory s(ev+n2w j)%w=memory u(ev+n2w j)%w).
{ intros j J.
assert(Af:operand_stack_field ev(ev+n2w j)%w)by(exists j;split;[destruct J as[-> | ->];cbn;tauto|reflexivity]).
destruct(source_work_total statement_steps preparation u)as(jj & W).
destruct(normal_preparation_mapped_trace u s jj(proj1 Mu) Prep W)
as[(Eq & _)|(en & fin & v & cost & C' & SameE & Body & Grade & End & _ & _ & Inside)].
- now rewrite(f_equal fst Eq:memory s=memory u).
- assert(Cut:lower<=clock fin)by(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Prep Body);lia).
rewrite(f_equal fst End:memory s=memory fin),(OpF u en fin ev rec v SiteU ActU CurU Layout Gap Inside SameE Body Cut _ Af).
now rewrite(f_equal fst SameE:memory en=memory u). }
pose proof(path_mapped _ _ _ _ Map At)as Mx.
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
assert(Mz:mapped z).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dz & _ & _ & _ & _ & _ & Cz & _).
split;[rewrite <-Cz;exact(proj1 Mx)|rewrite <-Dz;exact(proj2 Mx)]. }
assert(Sz:memory_globals z=memory_globals s)by exact Same.
destruct(packet_mg_transfer s z ev rec Sz Ms Mz Ps)as(Pz & Oz).
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qz13c7.preparation_keeps_key_when_returning u s (strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.Qz13c7.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qz13c7.preparation_keeps_key_when_returning u s (strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.Qz13c7.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Active. }
assert(WhereZ:forall c,owned_packet_cell z ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n rec+104<=w2n c /\w2n c<w2n ev))
by(intros c O;exact(Where c(Ou c(Os c(Oz c O))))).
destruct(snapshot_packet z x ev rec w Mz Mx Curz Snapshot Store Layout Gap Pz WhereZ)as(Px & Ox & Kx).
destruct(snapshot_store_effect z x rec w Curz Snapshot Store)as(Gx & _).
assert(Mzs:memory z=memory s)by exact(f_equal fst Same).
assert(Mud:memory u=memory done_)by exact(f_equal fst OutData).
assert(F8:forall j,(j=8 \/j=232) ->memory x(ev+n2w j)%w=memory done_(ev+n2w j)%w).
{ intros j J;rewrite(Kx j ltac:(destruct J as[-> | ->];auto)),Mzs,(Ops j J),Mud;reflexivity. }
assert(F88:memory x(ev+n2w 88)%w=memory done_(ev+n2w 88)%w)
by(rewrite(Kx 88 ltac:(auto)),Mzs,K88s,Mud;reflexivity).
exists ev,rec,l;rewrite Gx.
split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|split;[exact Px|split]]]]]].
- intros c O;exact(WhereZ c(Ox c O)).
- split.
+ intros base cap B8 B232;apply Pl;unfold gas_cell in *;[rewrite <-(F8 8(or_introl eq_refl));exact B8|rewrite <-(F8 232(or_intror eq_refl));exact B232].
+ unfold gas_cell in *;rewrite F88;exact L88.
Qed.
End Qz31c4.

Module Qz31c5.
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
Import Qz1b1d Qz21d2 Qz21d4 Qz12c Qzd Qz257 Qz258 Qz2e8 Qz362 Qz361 Qz37d Qz13c3 Qz96 Qz2d0 Qz136 Qz1b20 Qzd9f Qz377 Qz483 Qz1e Qz1b17 Qz2ef Qz1b4a Qz375 Qz1ba5 Qz1b2a Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qz1b32 Qz1b3b Qz374 Qzee5 Qz1a0.
Import Qza14 Qz1b31.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.


Theorem timed_starter_packet input ctxt s0 k s t ev rec ret cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
(forall a,owned_packet_cell s ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
forall r z,evaluate(prologue,en)=(r,z) ->finish_or_error r ->clock t<=clock z ->
forall a,owned_packet_cell s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame en a) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
fresh_logs_above s ev cut ->scratchStart<=w2n cut ->starter_log t ev /\
full_packet t ev rec /\(forall a,owned_packet_cell t ev a ->owned_packet_cell s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(frame_start_bound_result _ _ _ (proj1 Ms) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:memory_globals en=memory_globals s)by(unfold memory_globals;rewrite Mem,Glo;reflexivity).
destruct(q_transfer s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen & Oen & _ & _ & _).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\finish_or_error rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,handler_outside ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_frame_keys st u ev rec err rv [strlit "heap_ptr"] heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+ rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Hb & Kb).
pose proof(reached_return_time _ _ _ _ Site)as Zt;rewrite Run,B in Zt;cbn[snd]in Zt.
specialize(Move en Site Entry rr z B Flow Zt).
destruct(startup_tail_writes _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,handler_outside ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(mapped_preserved _ _ _ _ B Men)as Mz.
pose proof(mapped_preserved _ _ _ _ Run Ms)as Mt.
destruct(prologue_keeps_packet input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R])) B Flow)as(Pz & Oz & K8 & K232 & K88).
assert(Hpz:exists hp,heap_ptr_at z hp)
by(destruct Pz as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp & H & _);exists hp;exact H).
destruct Hpz as(hp & Hpz).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->handler_outside ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia
|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,owned_packet_cell z ev a ->memory t a=memory z a)
by(intros a A;exact(Kt a(cell_handler_outside z ev rec hp a(full_pair z ev rec Pz)Fr Hpz Rlow A))).
split.
2:{
split;[|split;[|split;[|split]]].
- apply(full_packet_frame z t ev rec Pz(mapped_addrs z t Mz Mt));[|exact Keep].
intros low(h & H & L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(owned_cell_transfer z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
}
assert(Fen:fresh_logs_above en ev cut).
{ unfold fresh_logs_above,gas_cell;rewrite Mem;exact Fresh. }
destruct(prologue_starter input ctxt s0 k en z rr ev rec cut D M Ren
ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Move a (or_introl(Oen a A))) Fen High B Flow)
as(l & data & Lo & Buf & Header & Slot & Data & Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i [0;16] ->gas_cell t l i=gas_cell z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold gas_cell;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End Qz31c5.

Module Qz31c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b29 Qz12c Qzd Qz4f8 Qz788 Qz13c6 Qz2e6 Qz45f Qz248 Qz37d Qz13c3 Qz96 Qz2d0 Qz136 Qz13c4 Qz1b20 Qzd9f Qz26 Qz30a Qz306 Qzec1 Qz1b31 Qz377 Qz1e Qz95b Qz2c4 Qz9ea Qz5dd Qz3ba Qz1c60 Qz97d Qz869 Qz197c Qz5d8 Qz1b17 Qz2ef Qz7ca Qz9d6 Qzeb Qz633 Qz36b Qzec0 Qz1ba6 Qz2008 Qz2c88 Qz1ba5 Qz1b41 Qz1d0 Qza1 Qz1857 Qzecf Qz312 Qz1b3c Qz2e4 Qz34c Qz1cf1 Qz1e3 Qzf Qz15 Qz6f Qz13c7 Qzaf.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Local Example prepare_heap_checks:check_marks [] depth_prepare=true /\writes_other_heap depth_prepare=true /\
excludes_site mem_init_mark after_memory_init depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* depth_prepare keeps the full packet of the opened frame whose owned cells are the handles or log-field cells above the cut. *)



(* The whole preparation block keeps the opened frame's full packet (it writes only through depth_prepare). *)



(* The root launch tail carries the opened frame's full packet, its placement, and the log handle. *)
End Qz31c6.

Module Qz31c7.
Import Qz319f Qz31bc Qz31bd Qz31c0 Qz31c2 Qz31c4 Qz31c1.
Import Qz1f77 Qzda0.
Import Qzb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1c64 Qz2d4 Qzf02 Qz9c Qz96 Qz483 Qz2d0 Qzd9f Qz1029 Qz95b Qz1e3 Qz97d Qz955 Qz18e.
Import Qz1c65 Qz1b97 Qz16d1 Qz78f Qz257 Qz37d Qz255 Qz125c.
Import Qz1b3b Qz341 Qz1e2 Qz1c63 Qz1ee3.
Import Qz362.
Import Qzf68.
Import Qz12c Qzd Qz2e6 Qz136 Qzc4 Qz1ba0 Qz7ca Qz375 Qz1c62 Qz1ee8 Qz1dd Qz1d0 Qza0 Qz312 Qz37b Qzf Qz15 Qz13c7 Qz95e Qz787 Qz1ee9.
Import Qz1eea Qz1b40 Qz1b3f Qz782 Qz791 Qz3ba Qz4f8 Qz13c3 Qz13c4 Qz876 Qz1b41 Qz31a0 Qze6e Qz79a Qz1e Qz26 Qz2ef Qz30f Qz13cc.
Import Qzda0 Qzee1 Qz1cb9.
Import Qz1b4a Qz788.
Import Base.
Import panLang.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.
Import Qz1abb Qz1ee2 Qz12c Qz136 Qz36b Qzd9f Qz375 Qz1ee3 Qz1b4a Qz202 Qz12dc Qz788 Qz1ee4 Qz9cc Qza1.
Import Parameters.
Import extra.
Import Qz12ca Qz118d Qze0d.
Import Qz1ee8 Qz1b41 Qz31a0 Qz13cc.
Import Qz1ca6 Qz1eeb Qz861 Qz860 Qz85f Qz12dc Qz255 Qz85c Qz85b Qz85e Qz85a Qzb4 Qz45f.

Import Qz1eec.
Import Qz2008 Qz95e Qz95d.
Import Qz95a Qz1c61 Qz1b4d Qz1b49 Qz16db Qz2e6 Qz787 Qz16ca Qz959 Qzfe8 Qz957 Qz248 Qz13c7 Qz1b4c Qz7ca Qz87a Qz312 Qz37b Qz788 Qz782.
Import Qza0 Qz95b.
Import Qz13c3 Qz1029.
Import Qz1b83 Qz1c63 Qz1c5e Qz786 Qz13c4 Qz96 Qz1b4a Qzd9f Qz1e.
Import Qz1b3b Qz362 Qz2d0 Qz953 Qz9c Qza14 Qz6f.
Import Qz785 Qz489 Qza1 Qz375 Qz4bc Qz15 Qz1d0 Qz1dd Qzf Qzd Qz30f Qz1e3 Qz483 Qz487 Qz78f Qz1b97 Qz1ba0 Qz136 Qz257 Qz37d.
Import Qzc4 Qzee1 Qz12c Qz1cb8.
Import Qz200a Qz2011.
Import Qz16d1.
Import list.
Import Qz1b85 Qz78f Qz13ba Qz13c0 Qz16c5 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz16db Qz16ca Qz16af Qz37d Qz257 Qz136 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e3 Qz1257 Qz125c Qz3c6 Qz483 Qzfe8 SiteEm.
Import Qz1b97 Qz200a Qz200b Qz200c Qz200d Qz200e Qz200f.
Import Qz1ba0 Qz96.
Import Qz1c62 Qz1c64 Qz2012 Qz2010 Qz1b4a Qz1eec Qz13c7 Qz13c4 Qz1f62.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz2e0e.
Import Qz318d.
Local Opaque evaluate guest_table guestAst.
Theorem root_transfer_high_timed_exited input ctxt s0 k cut x en r fin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start cut ->saved_pair_words Qz15.entry_call start cut ->
setter_tables_from start(cut+1) ->exited_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz15.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
forall cell,w2n rec<=w2n cell ->transfer_call_frame en cell.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(timed_prepared_scratch_cap start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
destruct(gas_cell en ev 112)as[msg]eqn:Ptr.
intros cell Later.
destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(prologue_domains en fin ev msg r Even Ptr Run NoErr)as(D1 & D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _ (quiet_excludes_move_ether en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->scratch_order(w2n w)(globals en) ->transfer_call_frame en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia.
Qed.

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
Import SourceSemantics.
Import Parameters.
Import Qz1f73 Qz21d5 Qz21d2 Qz12c Qzd Qz257 Qz37d Qz13c3 Qz96 Qz2d0 Qz136 Qz1b20 Qzd9f Qz26 Qz169f Qz377 Qz1e Qz2c4 Qz1b17 Qz2ef Qz7ca Qz1ba6 Qz1b4a Qz375 Qz1dd Qz1b41 Qz31a0 Qz95c Qz1d0 Qza0 Qza1 Qz1930 Qz312 Qz1b3c Qzf Qz15 Qz13c7 Qz1e2 Qzc7.
Import Qz1e3 Qz31c5 Qz31c6 Qz2018 Qz1feb Qz483 Qz2008 Qz1f62 Qz1ee8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz318d.
Local Opaque evaluate guest_table guestAst.
Theorem timed_call_starter_timed_exited input ctxt s0 k x y ev rec cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start process_launch_tail x ->
evaluate(Qz312.start_call,x)=(None,y) ->
empty_word x ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet x ev rec ->
(forall a,owned_packet_cell x ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,owned_packet_cell x ev a ->w2n rec<=w2n a) ->
unpaired_releases_from Qz15.entry_call start cut ->saved_pair_words Qz15.entry_call start cut ->
setter_tables_from start(cut+1) ->exited_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock y ->
fresh_logs_above x ev (rec+n2w 103)%w ->starter_log y ev /\
full_packet y ev rec /\(forall a,owned_packet_cell y ev a ->owned_packet_cell x ev a) /\
memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w /\memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w /\
memory y(ev+n2w 88)%w=memory x(ev+n2w 88)%w.
Proof.
intros D start M At Call Empty Act Cur Fr Gap Rlow Pk Scr Out Bound U P Se Auth Sites Time Fresh.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(mapped_preserved _ _ _ _ Call Mx)as My.
pose proof(evaluate_clock _ _ _ _ Call)as Le.
pose proof(normal_call_has_clock _ _ _ _ _ Call)as Tick.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & [= <-] & L & Body & _ & ->).
destruct(Qz169f.fs_lookup)as(ps & Fn).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(En:Qz1d0.entry_call x(strlit "frame_start")[](function_body guestFn_frame_start)ls sh).
{ exists [];split;[reflexivity|split;[exact L|exact Tick]]. }
assert(Act2:reached Qz15.entry_call start (function_body guestFn_frame_start) entry).
{ refine(reached_child _ _ Qz312.start_call x _ _ _ (called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
pose proof(path_mapped _ _ _ _ M Act2)as Men.
assert(MG:memory_globals entry=memory_globals x)by reflexivity.
destruct(packet_mg_transfer x entry ev rec MG Mx Men Pk)as(Pen & Oen).
assert(High:scratchStart<=w2n(rec+n2w 103)%w).
{ rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
assert(Move:forall en,reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
forall r z,evaluate(prologue,en)=(r,z) ->finish_or_error r ->clock last<=clock z ->
forall a,owned_packet_cell entry ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame en a).
{ intros en Here Frame r z Run Good Z a A.
change(cut<=clock last)in Time.
refine(root_transfer_high_timed_exited input ctxt s0 k cut x en r z ev rec D U P Se Auth
Sites (N.le_trans _ _ _ Time Le) At Act Cur
(reached_trans _ _ _ _ _ _ Act2 Here) Frame Run Good (N.le_trans _ _ _ Time Z) a _).
destruct A as[Own|[-> | ->]];[exact(Bound a(Oen a Own))| |];
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(timed_starter_packet input ctxt s0 k entry last ev rec ret (rec+n2w 103)%w D M Act2 Empty Act Cur Fr Gap Rlow Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A)) Move Body Fresh High)
as(Log & Pl & Ol & K8 & K232 & K88).
split;[exact Log|].
pose proof(mapped_preserved _ _ _ _ Body Men)as Ml.
destruct(packet_mg_transfer last(set_locals(locals x)last)ev rec eq_refl Ml My Pl)as(Py & Oy).
split;[exact Py|split;[intros a A;exact(Oen a(Ol a(Oy a A)))|split;[exact K8|split;[exact K232|exact K88]]]].
Qed.
Theorem timed_driver_packet_fields_timed_exited input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->
timed_transfer_sites start (lower+1) ->
reached Qz15.entry_call start driver head ->lower+1<=clock head ->
beacon_packet_fields head.
Proof.
intros D start U P Setters Rows Sites At Time ev rec Ev Cur.
pose proof(proj1(completed_authorizations_up start lower (lower+1) ltac:(lia) Rows))as Auth.
pose proof(return_receipt_packet_authorizations input ctxt s0 k lower D U P (proj2 Rows))as Auth136.
pose proof(return_prepared_authorization_fields input ctxt s0 k lower D U P (proj2 Rows))as Fields.
pose proof(return_guarded_depth_operands input ctxt s0 k lower D U P Setters
(return_preparation_field_authorizations input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain _ _ _ D)]).
destruct(timed_driver_startup_cutoff _ _ C At)as(x & y & Cl & Cy & Xt & Call & End).
assert(Cx:=path_code _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold active_child in Ev;rewrite Eq in Ev,Cur.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(Qz312.start_call,x) Cx eq_refl _ _ Call)in Ev.
rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qz312.start_call,x) Cx eq_refl _ _ Call)in Cur.
destruct(return_receipt_launch_tail_packet input ctxt s0 k x lower D U P Setters Auth136 (proj2 Rows) OpF ltac:(lia) Xt)
as(ev' & rec' & l & Evx & Curx & Fr & Rlow & Gap & Px & Where & Pl & L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,owned_packet_cell x ev a ->scratchStart<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,owned_packet_cell x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)
by(intros a A;destruct(Where a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(prepared_ordered_logs_exited input ctxt s0 k x (lower+1) D U P (setter_tables_next _ _ Setters) Auth ltac:(lia) Xt)
as(e & r & E & R & _ & _ & _ & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Bound:forall a,owned_packet_cell x ev a ->w2n rec<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(mapped_preserved _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(timed_call_starter_timed_exited input ctxt s0 k x y ev rec (lower+1) D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out Bound
U P (setter_tables_next _ _ Setters) Auth Sites ltac:(lia) Fresh)
as((q & data & Above & _ & _ & Handle & Ptr & Cap) & Py & Oy & K8 & K232 & K88).
destruct(packet_mg_transfer y head ev rec End My Mh Py)as(Ph & Oh).
pose proof(f_equal fst End:memory head=memory y)as Mhy.
assert(Slot:gas_cell head ev 88=panSem.Word l)by(unfold gas_cell in *;rewrite Mhy,K88;exact L88).
exists l;refine(conj Ph(conj _(conj Slot(conj (fun a A=>Scr a(Oy a(Oh a A))) _)))).
- intros base cap B8 B232;apply Pl;unfold gas_cell in *;[rewrite <-K8,<-Mhy;exact B8|rewrite <-K232,<-Mhy;exact B232].
- unfold gas_cell in *;rewrite Mhy in Slot |- *.
rewrite Handle in Slot;injection Slot as <-.
split;[exact Cap|intros d Read;rewrite Ptr in Read;injection Read as <-;exact Above].
Qed.
End Qz31c7.

Module Qz31c8.
Import Qz31c1.
Import Qz12c.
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
Import Qz15 Qzede Qz95c Qz7ca Qz257 Qz37d Qz312 Qz2df Qz1d0 Qz1dd Qzd Qzf Qz26 Qz377 Qz45f Qz1e Qz136 Qz33e Qz2c4 Qzd9f Qz1e3 Qza0 Qz207 Qz206.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13d3 Qz111c Qz782 Qz70 Qzf58 Qz6de.
Import Qz13e8 Qz1230 Qz197c Qz122f Qzf0e Qz7cd Qzaf Qz13c8 Qz869 Qz788 Qz13d6 Qz5dd Qz3bb Qz4af Qz341 Qz340 Qzef0 Qz1e2 Qz96 Qzc4 Qz1e Qz2d0 Qz36b Qzec0 Qz2ef Qz34e Qz9c Qz9d.

Import Qz1b3d Qz1b41 Qz31a0 Qzfc5 Qz175d Qz11ad Qz115d Qz1b33 Qzc Qz95b Qz30f Qz791 Qz2ac5 Qz87a ProtectedGlobal Qz258 Qz351 Qz6f Qzeb Qz3ba.
Theorem return_guarded_launch_buffer input ctxt s0 k lower x ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_buffer_authorizations start lower ->
reached Qz15.entry_call start process_launch_tail x ->active_child x ev ->lower<=clock x ->
placed_frame_buffer x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(timed_snapshot start x (proj1 M) Xt)as(post & z & T & Ready & Store & Eq & w & Snap).
destruct(timed_preparation_origin start post (proj1 M) Ready)as(open & s & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(Site:reached Qz15.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(initialized_preparation_buffer input ctxt s0 k lower s D U P Site ltac:(lia))
as(child & rec & Fr & Lo & Gap & (Ev & R & Empty & Stack) & Buf).
pose proof(normal_preparation_keys s post(path_code _ _ (proj1 M) _ _ Site)Run)as Keys.
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold active_child in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as <-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval z _ rec 24 Cz) (Snap:eval z (Var Local(strlit "snapshot"))=_) Store)as(_ & _ & Keep).
assert(Bpost:placed_frame_buffer post child).
{ destruct(source_work_total statement_steps preparation s)as(j & W).
destruct(normal_preparation_mapped_trace s post j(path_code _ _ (proj1 M) _ _ Site) Run W)
as[(Same & _)|(en & last & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
- exact(buffer_data_transfer s post child Same Buf).
- apply(buffer_data_transfer last post child End).
apply(buffer_fields_transfer en last child).
+ exact(full_globals_sound _ _ (@checked_keys_sound _ _) _ depth_keeps_frame_floor en last _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Site Inside)) Body).
+ intros i I;apply(return_guarded_depth_fields input ctxt s0 k lower buffer_header_field (fun ev a H=>or_intror H)
D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
* pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Run Body);lia.
* exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+ exact(buffer_data_transfer s en child Same Buf). }
apply(buffer_fields_transfer z x child);[now rewrite G| |exact(buffer_data_transfer post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi.
unfold buffer_offset in I;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz31c8.

Module Qz31c9.
Import Qz319f Qz31bc Qz31bd Qz31c1 Qz31c8.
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

Import Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz362 Qz13e8 Qz37d Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qzfc5 Qz26 Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz1e Qz95b Qz2c4 Qz1ba0 Qz3ba Qz197c Qz2ef Qz7ca Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz31a0 Qz95c Qz1d0 Qza0 Qz1930 Qz312 Qz1b3c Qz782 Qz1e3 Qzf Qz15 Qz6f Qz11ad Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz1e2 Qzc7 Qz787.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz318d.
Local Opaque evaluate guest_table guestAst.
Theorem payment_root_at_timed_exited input ctxt initial k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->exited_authorizations start lower ->
timed_transfer_sites start lower ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
forall s,lower<=clock s+1 ->reached Qz15.entry_call start driver_body s ->root_structure s.
Proof.
intros D start Setters Auth Sites U P.
apply(timed_launch_with_returning_prologue input ctxt initial k lower D).
- intros x Time At;exact(prepared_message_root_exited input ctxt initial k x lower D U P Setters Auth Time At).
- intros x en fin r ev rec Cut Origin Site Frame Root Record Floor Gap Run End Time.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:singleton_root en ev rec)by(change(singleton_root(state_frame en)ev rec);rewrite Frame;exact Root).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply frame_address;destruct Record as(_ & Room & _);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia. }
destruct(gas_cell en ev 112)as[msg]eqn:Ptr;destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
+ destruct(prologue_active_globals en fin r (path_code _ _ C0 _ _ Site) Run)as[Ev Cur].
destruct Re as(E & C & T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold gas_cell;rewrite(initialized_quiet_prologue_cell input ctxt initial k en ev msg (rec+n2w 16)%w r fin
D Site E Record ltac:(lia) ltac:(left;lia) Ptr Quiet Run End);exact T.
+ destruct(prepared_fresh_log_outcomes_exited input ctxt initial k x lower D U P Setters Auth Cut Origin)as(e & cursor & E & R & Fresh).
rewrite(proj1 Root)in E;injection E as <-;rewrite(proj1(proj2 Root))in R;injection R as <-.
assert(FreshEn:fresh_logs_above en ev(rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
refine(prologue_return_from_move input ctxt initial k lower x en r fin ev rec D U P FreshEn Cut Origin Site Frame Root Record Floor Gap Run End Time _ (modexp_division_frame (rec+n2w 16)%w ltac:(lia))).
exact(Sites x en r fin ev rec msg Cut Origin Site Frame Root Record Floor Gap Run End Time Ptr Busy).
Qed.
Theorem payment_prologue_fields_timed_exited input ctxt s0 k cut x en r fin ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start cut ->saved_pair_words Qz15.entry_call start cut ->
setter_tables_from start(cut+1) ->exited_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz15.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
precompile_observed_cell_bf ev a ->w2n ev<=w2n a ->
memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(gas_cell en ev 112)as[msg]eqn:Ptr;destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
- exact(initialized_quiet_prologue_observed_bf input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(prepared_fresh_log_outcomes_exited input ctxt s0 k x cut D U P Setters Auth Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply frame_address;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:fresh_logs_above en ev(rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(timed_prepared_scratch_cap start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
assert(Scopes:forall w,scratchStart<=w2n w ->scratch_order(w2n w)(globals en) ->transfer_call_frame en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(startup_prologue_record_word input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:scratch_order(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=guest_table)by exact(path_code _ _ Ce _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qz125c.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_bf input ctxt s0 k site y args ls rt ev a o z D
(Qz1e3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good).
Qed.
Theorem payment_root_placement_timed_exited input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
depth_operand_fields start lower ->setter_tables_from start(lower+1+1) ->exited_authorizations start (lower+1) ->
timed_transfer_sites start (lower+1) ->
forall head,reached Qz15.entry_call start driver head ->lower+1<=clock head ->root_operand_placement head.
Proof.
intros D start U P Depth Setters Auth Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
apply(root_placement_from_fields1 input ctxt s0 k lower D U P).
- intros s t ev Site E Time Run a A;destruct(source_work_total statement_steps preparation s)as(j & W).
destruct(normal_preparation_mapped_trace s t j(path_code _ _ (proj1 M) _ _ Site) Run W)
as[(Eq & _)|(en & fin & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
+ now rewrite(f_equal fst Eq:memory t=memory s).
+ destruct(preparation_record_layout input ctxt s0 k lower s D U P Site ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(child & rec & Ev & Fr & Cur & Lo & Gap).
unfold active_child in E,Ev;rewrite Ev in E;injection E as <-.
assert(Cut:lower<=clock fin)by(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Run Body);lia).
rewrite(f_equal fst End:memory t=memory fin),(Depth s en fin child rec v Site Ev Cur Fr Gap Inside Same Body Cut a A).
now rewrite(f_equal fst Same:memory en=memory s).
- intros x y ev At E Time Call a A;pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P At ltac:(lia) E)as(rec & Fr & Cur & Lo & Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D At ltac:(cbn;auto))as Empty.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Mx);apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(operand_stack_field_offset ev rec a Fr Gap A))as Outside.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(normal_call_has_clock _ _ _ _ _ Call)).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct(classic(quiet_system_message x ev))as[Q|B].
+ exact(proj2(quiet_start_table_words en last ev rec ret Mx Empty E Cur Fr Gap Q Body) a Outside).
+ assert(Entry:reached process_launch_tail x (function_body guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with (rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(function_body guestFn_frame_start)en prologue pen ->
state_frame pen=state_frame en ->evaluate(prologue,pen)=(rr,z) ->finish_or_error rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Body Do)as T.
destruct A as(i & Ii & ->).
assert(Hi:w2n ev<=w2n(ev+n2w i)%w)by(assert(Ib:i<=232)by(cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia).
refine(payment_prologue_fields_timed_exited input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur
(Qz1e3.reached_trans _ _ _ _ _ _ At(Qz1e3.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
left;right;exists i;split;[cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];tauto|reflexivity]. }
exact(proj2(startup_protected_cell en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem payment_root_buffer_timed_exited input ctxt s0 k lower head ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_buffer_authorizations start lower ->exited_authorizations start (lower+1) ->
timed_transfer_sites start (lower+1) ->
reached Qz15.entry_call start driver head ->lower+1<=clock head ->active_child head ev ->
placed_frame_buffer head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(timed_driver_startup_cutoff _ _ (proj1 M) At)as(x & y & Cl & Cy & Xt & Call & End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:active_child x ev).
{ unfold active_child in *;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(Qz312.start_call,x)(proj1 Mx) eq_refl _ _ Call)in Active;exact Active. }
pose proof(return_guarded_launch_buffer input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P Xt ltac:(lia) E)as(rec & Fr & Cur & Lo & Gap).
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D Xt ltac:(cbn;auto))as Empty.
apply(buffer_data_transfer y head ev End).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(normal_call_has_clock _ _ _ _ _ Call)).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(placed_frame_buffer last ev).
destruct(classic(quiet_system_message x ev))as[Q|B].
- exact(quiet_start_buffer en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached process_launch_tail x (function_body guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with (rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(buffer_fields_transfer en last ev);[exact(unchanged_frame_pointer (function_body guestFn_frame_start) en last _ (proj1 Mx) ltac:(vm_compute;reflexivity) Body)| |exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:handler_outside ev rec a).
{ unfold a;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;unfold buffer_offset in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(function_body guestFn_frame_start)en prologue pen ->
state_frame pen=state_frame en ->evaluate(prologue,pen)=(rr,z) ->finish_or_error rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold buffer_offset in I;rewrite frame_slot_offset by(pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(payment_prologue_fields_timed_exited input ctxt s0 k(lower+1)x pen rr z ev rec a D U P (setter_tables_next _ _ Setters) Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur
(Qz1e3.reached_trans _ _ _ _ _ _ Xt(Qz1e3.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(startup_protected_cell en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qz31c9.

Module Qz31ca.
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
Import Qz1d8a Qz21ad Qz218e Qzd77 Qz172c Qz1a9c Qzd6c Qz1ac2 Qz2e75 Qz30e3 Qz30e6 Qzf20 Qz819 Qza12 Qz1a0 Qzdfe.
Import Qz1a70.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma store_operand (s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap s t ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op (RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep).
pose proof Prefix as((hp & H & A & Cap & _) & _).
pose proof Op as(G & D & Byte & K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(owning_heap_frame s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- refine(cache_heap_step s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A (conj(N.le_refl _)Cap) _ D Byte _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;now rewrite G.
+ intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(operand_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner B L Op Rows).
Qed.

(* Cache relocation does not change the registered inner rows. The
   growth rule works for arbitrary packet locations fixed at entry. *)
Theorem store_bundle_read (s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
preserves_reservations s t bs tx msg fence first /\
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner /\
exists post,placed_prefix t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg post /\forall hp,heap_ptr_at s hp ->cache_separation_step hp item post) ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder Low After (RT & item & address & inner & Cache & Gaps & Loc & High & Rows & Sep) Read.
assert(Clear:forall r,List.In r inner ->apart_from(instance_segments item)r).
{ intros q I b len c k Seg;exact(Sep q I b len c k (or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(Keep & Next & it & Pc & New & Grow).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(H & _ & _ & _ & Tx & Fence & Msg & Bound & _).
specialize(Grow hp H).
split;[exact(Keep X RT)|].
exists it,address,inner;refine(conj Pc(conj New(conj _(conj _(conj Next _))))).
- exact(Grow log journal_bytes Low ltac:(vm_compute;discriminate) ltac:(lia) Loc).
- intros b len Part.
destruct RT as(h & _ & _ & _ & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
destruct(Bounds b len Part)as(Min & Size & End).
exact(Grow b len Min ltac:(lia) End (High b len Part)).
- intros q I b len c k Part Seg.
destruct Part as[P|[P|P]].
+ exact(Sep q I b len c k (or_introl P) Seg).
+ exact(Sep q I b len c k (or_intror(or_introl P)) Seg).
+ pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
destruct(inner_segment_span s hp q c k Rq Seg)as(Lc & Width & End).
pose proof(proj1 Rq)as Base;change(2701131776<=w2n(table_address q))in Base.
assert(Apart:forall d size,instance_segments item d size ->segment_apart c k d size).
{ intros d size Hit;destruct(Clear q I d size c k Hit Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia) ltac:(lia) End Apart b len P);[right|left];assumption.
Qed.
End Qz31ca.

Module Qz31cb.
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
Import Qz1cd5 Qz1f5c Qz21cc Qzd77 Qz172c Qz1a9c Qz1210 Qzf0f Qz2e75 Qz3062 Qz30e2 Qz15d0 Qz1ba7 Qz1b21 Qzf20 Qz1a0.
Import Qz21dd Qz265b Qz1a68.
Import Qz1f6e Qza12.
Open Scope N_scope.

(* Separation depends only on the row witnesses, even if a writer
   modified unrelated words in the block record. *)
Lemma same_rows_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h os fs ws owns:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros (H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
(Pt & Al & Max & Bl & Tx & Fence & Msg & Top & Bs & Ts & Ot & Rt & Wt & Gt & Unique & _)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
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
subst os' fs' ws';exists h,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique Bounds'))))))))))))))).
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Theorem storage_rows_growing {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
preserves_regions s t bs tx msg fence first ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(reserved_chain s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->apart_from(packet_allocations s p)q) ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
(reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) \/
(forall base,heap_ptr_at s base ->w2n base<=w2n b)) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros builder ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
CC Move Rows Step.
destruct(CC ws item Cache Place Gaps)as(Live & Placed).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
assert(Same:forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
{ intros owns Own;destruct(Move owns Own)as(more & Rt & Sub).
exact(runtime_subset t bs tx msg fence first owns more Rt Sub). }
split;[|exact Same].
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(Same _ Tables))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev0)|New].
- exact(High Old ws item Cache u v Hit b len Prev0).
- intros d size Seg _;right.
destruct Cache as(h & H & _ & _ & Min & Ready).
exact(N.le_trans _ _ _ (proj2(proj2(cache_regions_fit s h ws item Min Ready d size (or_intror Seg))))(New h H)). }
assert(Clear:reserved_chain s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->apart_from(packet_allocations s p)q).
{ intros Res p v I q Hit b len c k Part Seg.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext Hit hp old fresh warm Lay))as Rq.
refine(Apart hp q (proj1 Lay) Rq (Reg q Hit) b len c k (or_introl _) Seg).
split;[exact Res|exists p,v;auto]. }
destruct(Rows address lo inner Prev Clear)as(nextP & (rn & Data) & Floor).
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(reusable_address_unique t top h q r Q Ready Eq);subst q.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Prev0|New].
+ exact(Apart hp r (proj1 Lay) Rq (Reg r I) b len c k (or_introl Prev0) Seg).
+ right;exact(N.le_trans _ _ _ (ready_segments_below s hp r c k Rq Seg)(New hp (proj1 Lay))).
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
refine(Apart hp r (proj1 Lay) Rq (Reg r I) b len c k (or_intror _) Seg).
split;[exact Above|exists ws,item;auto].
Qed.

Theorem storage_rows_moving {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
preserves_regions s t bs tx msg fence first ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros builder Head CC Move Rows Step.
refine(storage_rows_growing s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move (fun a l i R _=>Rows a l i R) _).
intros Res p r I b len Rel;left;exact(Step Res p r I b len Rel).
Qed.

Theorem storage_rows_step {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
(forall hp os fs hot,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp os fs hot ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first hp os fs hot) ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros builder Head CC Layout Rows Step.
split.
{ pose proof Head as((ws & item & Gap & Place & Cache & _) & _).
exists ws,item;exact(conj Cache(proj1(CC ws item Cache Place Gap))). }
refine(storage_rows_moving s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC _ Rows Step).
destruct Head as(_ & _ & _ & address & lo & prior & Low & R & Fl & Apart).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
intros owns Own;exists owns;split;[|auto].
exact(same_rows_reservations s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm owns
Lay (Layout hp old fresh warm Lay) Own).
Qed.
End Qz31cb.

Module Qz31cc.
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
Import Qz21dd Qz1cd5 Qz1f5c Qz21cc Qzd77 Qz1a9c Qz1f6e Qza0 Qz2e75 Qz30e3 Qz30e2 Qz31cb Qz1ba7 Qz1a0.
Open Scope N_scope.

Definition cache_motion {F}(s t:state 64 F):Prop:=
forall hp ws item next,heap_ptr_at s hp ->live_cache s ws item ->live_cache t ws next ->
cache_separation_step hp item next.

Lemma cache_motion_witness {F}(s t:state 64 F) ws item next:
live_cache s ws item ->live_cache t ws next ->
(forall hp,heap_ptr_at s hp ->cache_separation_step hp item next) ->
cache_motion s t.
Proof.
intros A B Keep hp w i j H C D.
destruct(live_cache_unique s ws item w i A C)as(E & G);subst w i.
destruct(live_cache_unique t ws next ws j B D)as(_ & Eq);subst j.
exact(Keep hp H).
Qed.

Lemma cache_motion_frame {F}(x a u y:state 64 F):
state_frame a=state_frame x ->state_frame y=state_frame u ->
cache_motion a u ->cache_motion x y.
Proof.
intros Entry End Move.
change(cache_motion(state_frame x)(state_frame y));rewrite <-Entry,End;exact Move.
Qed.

Theorem storage_rows_motion {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
preserves_regions s t bs tx msg fence first ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
cache_motion s t.
Proof.
intros builder Head CC Move Rows Step.
split;[exact(proj1(storage_rows_moving s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move Rows Step))|].
destruct Head as((ws & item & Gap & Place & Cache & _) & _).
refine(cache_motion_witness s t ws item item Cache (proj1(CC ws item Cache Place Gap)) _).
intros hp H b len _ _ _ Clear;exact Clear.
Qed.
End Qz31cc.

Module Qz31cd.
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
Import Qz1cd5 Qz21ad Qzd77 Qz1a9c Qzd6c Qz31cc Qz2e75 Qz30e6 Qzf20 Qz819 Qza12.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A call which does not read storage keeps the same witness cache.
   Inner rows and runtime reservations may still change. *)
(* Preserve the cache, outer table address and requested storage floor
   together. Ordinary clients request zero and keep the tx baseline. *)
Definition storage_pin:Type:=(table_instance * (N * word 64))%type.
Definition pin_floor (tx:word 64)(tag:storage_pin):N:=N.max (w2n tx) (fst (snd tag)).

Definition pinned_bundle {F}(stamp:storage_pin)(s:state 64 F) bs pl rows n bo arr tx log buf msg fence first ws kb (X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X /\
exists item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg item /\
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
(forall b len,X b len ->forall c k,instance_segments item c k ->segment_apart b len c k) /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(pin_floor tx stamp)inner /\
(forall q,List.In q inner ->apart_from(fun b len=>X b len \/cache_regions ws item b len)q) /\ item=fst stamp /\ address=snd(snd stamp).

Section Fixed.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pack:=(fun x:state 64 F=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Pin:=(fun stamp (x:state 64 F)=>pinned_bundle stamp x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma pin_bundle x:Pack x ->exists stamp,Pin stamp x.
Proof.
intros(R & item & address & L & P & G & J & H & Rows & Sep).
exists (item,(0,address));split;[exact R|].
exists item,address,L;unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact(conj P(conj G(conj J(conj H(conj Rows(conj Sep (conj eq_refl eq_refl))))))).
Qed.

Lemma unpin_bundle stamp x:Pin stamp x ->Pack x /\live_cache x ws (fst stamp).
Proof.
intros(R & item & address & L & P & G & J & H & Rows & Sep & Eq & _).
subst item;split;[|exact(proj1(proj2 P))].
split;[exact R|].
exists (fst stamp),address,L;refine(conj P(conj G(conj J(conj H(conj _ Sep))))).
destruct Rows as(reg & Data & Low).
exists reg;split;[exact Data|].
intros ptr Registered;exact(N.le_trans _ _ _ (N.le_max_l _ _) (Low ptr Registered)).
Qed.

Lemma pinned_motion x y:Pack x ->(forall stamp,Pin stamp x -> Pin stamp y) ->
Pack y /\cache_motion x y.
Proof.
intros Pre Keep;destruct(pin_bundle x Pre)as(stamp & Initial).
destruct(unpin_bundle stamp y (Keep stamp Initial))as(Post & End).
split;[exact Post|].
refine(cache_motion_witness x y ws (fst stamp) (fst stamp) (proj2(unpin_bundle stamp x Initial)) End _).
intros base Top b len Min Size Bound Clear;exact Clear.
Qed.
End Fixed.
End Qz31cd.

Module Qz31ce.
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
Import Qz1cd5 Qz21cc Qz31cc Qz31ca.
Import Qz31cd Qza0.
Import Qz1d8a Qz21ad Qz218e Qzd77 Qz172c Qz1a9c Qzd6c Qz1ac2 Qz2e75 Qz30e3 Qz30e6 Qzf20 Qz819 Qza12 Qz1a0 Qzdfe.
Import Qz1a70.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Pin.
Context (stamp:storage_pin).
Local Abbreviation Pack:=(pinned_bundle stamp).

Lemma pinned_operand (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap s t ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op (RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep & Stable).
pose proof Prefix as((hp & H & A & Cap & _) & _).
pose proof Op as(G & D & Byte & K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(owning_heap_frame s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ (conj Sep Stable)))))).
- refine(cache_heap_step s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A (conj(N.le_refl _)Cap) _ D Byte _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;now rewrite G.
+ intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(operand_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx stamp) inner B L Op Rows).
Qed.

Lemma pinned_frame (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame t=state_frame s ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(pinned_operand s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(operand_heap_frame s s t Eq);repeat split;intros;reflexivity.
Qed.
End Pin.
End Qz31ce.

Module Qz31cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1cd1 Qz1f0d Qz1d8a Qz2118 Qz260d Qz21e1 Qz1f0f Qzd77 Qzd Qz257 Qzb Qz1cca Qz2e8 Qz200 Qz490 Qzd6c Qz483 Qz1cc3 Qz1e Qzfa Qzeb Qz1928 Qzf0e Qz1d0 Qza0 Qza1 Qz30e6 Qz31ca Qz13fd Qz1930 Qz1a68 Qzf Qz6f Qz13fe Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma store_bundle_frame (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame t=state_frame s ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(store_operand s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(operand_heap_frame s s t Eq);repeat split;intros;reflexivity.
Qed.

Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).
Lemma launch_bundle_dispatch (s u:S) op bs pl rows n bo arr tx log buf msg fence first ws kb X:
let Q:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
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
exact(pinned_frame cacheTag t (set_locals (locals s) z) bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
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
destruct(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)
as(RT & item & address & items & (Placed & Cache) & Gaps & Loc & High & Rows & Sep).
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(pinned_frame cacheTag last u bs pl rows n bo arr tx log buf msg fence first ws kb X Before After End).
split;[exact(runtime_tables_heap_frame entry last bs tx msg fence first X RT D B Keys ltac:(intros;apply Words;lia))|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ apply(cache_placed_slab entry last ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n heap_limit)with scratchStart in Max;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros q Bound;apply Words;lia.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first (pin_floor tx cacheTag) items Before After entry last (function_body guestFn_frame_exception) _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.

Lemma refund_bundle (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->refund_path s t ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Path (RT & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
split.
{ clear -Path RT;revert RT.
induction Path as[x y (G & D & B & K)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J];intro R.
- apply(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B);[intros;now rewrite G|exact K].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Low).
refine(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- exact(J(IH R)). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(refund_below_scratch s t Path);lia.
- exact(refund_cache s t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Path Prefix).
- exact(refund_rows s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End TrackCache.
End Qz31cf.

Module Qz31d0.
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
Import Qzb Qz200 Qz202 Qz274 Qz206 Qz203 Qzc4 Qz47f Qzeb Qz8a Qz22 Qz1d0 Qza0 Qzf Qz480 Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem history_iteration_results {F} root (start s t:state 64 F):
code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
(exists mid fin,reached root start frame_finish_select mid /\evaluate(frame_step_select,before_selection s)=(None,mid) /\
has_word mid(strlit "done")(n2w 1) /\state_frame mid=state_frame s /\evaluate(frame_finish_select,mid)=(None,fin) /\t=leave_local s fin(strlit "done")) \/
(exists pc u,let call:=frame_call_state(before_selection s)pc in reached root start frame_dispatch_call call /\
evaluate(frame_dispatch_call,call)=(None,u) /\t=leave_dispatch s u pc /\
eval s (gas_load(strlit "ev")0)=Some pc /\forall j,~cleanup_step s t j).
Proof.
intros C At E;destruct(step_decl_path _ _ _ _ _ _ _ _ At E) as(x & fin & [= <-] & Sq & B & ->).
destruct(seq_done _ _ _ _ B) as(mid & Left & Right).
assert(Visit:reached root start frame_step_select(before_selection s)) by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(selector_launch_path _ _ _ _ Visit Left) as [(D & Data)|(pc & u & Pc & Path & Call & ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(source_work_total statement_steps frame_dispatch_call(frame_call_state(before_selection s)pc)) as(n & N).
assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection s)pc) u n C Call N);
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st) in * end.
assert(Dl:has_word last(strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(source_work_total statement_steps frame_finish_select last) as(j & J);destruct(finish_skipped _ _ _ Dl Right J) as (-> & _).
exists pc,u;split;[exact Path|split;[exact Call|split;[reflexivity|split;[exact Pc|]]]].
intros j0 (m & final & k & Sel & Done & _).
lazymatch type of Left with evaluate(_,_)=(None,?mid0)=>change(evaluate(frame_step_select,before_selection s)=(None,mid0))in Left end;rewrite Left in Sel;injection Sel as <-.
change(has_word last (strlit "done")(n2w 1))in Done.
unfold has_word in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
End Qz31d0.

Module Qz31d1.
Import Qz274 Qzeb Qz6f.
Import Qz219b Qz1928 Qz1937 Qzdfe Qz1a0 Qzf0e Qzd77 Qz281.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1990 Qz47c Qz47d Qzb Qz1935 Qz200 Qz206 Qz207 Qz203 Qz13d6 Qzd6c Qz482 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qz8a Qz1dd Qz1d0 Qza0 Qz2ea5 Qz1988 Qzf.
Import Qz31d0 Qz274 Qz47f Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Give each edge the actual enabled head and the local clock cutoff.
   Finishing the root cannot reach another enabled iteration. *)
Section PrefixFloor.
Context {F:Type}(head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64)(low:N)(Live:state 64 F->Prop).
Let P:state 64 F->Prop:=beacon_live bs pl rows n bo arr tx log buf address msg fence first low.

(* Even a state-dependent early exit or stack underflow keeps the old
   heap and the journal globals. No new storage address is registered. *)
Lemma history_floor_priced (a out:state 64 F) (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped a ->driver_stack_placed a ->priced_stack_at a op ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P a ->P out.
Proof.
intros Before After M (ev & rec & Fe & Small & Gap & Stack) Price Fetch Call LiveA.
pose proof LiveA as(_ & (_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & Hp & Al & Hi & _) & _) & _).
destruct(priced_dispatch_footprint a out ev rec hp op Price Fetch M Fe Small Gap Stack Hp Hi Call)as(_ & K & W).
pose proof(priced_dispatch_counters a out ev rec op M Fe Stack Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(floored_live_heap a out hp hp bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first low LiveA _
(J Qz281.journal_key ltac:(cbn;tauto)) (J (strlit "journal") ltac:(cbn;tauto))
(J (strlit "journal_cap") ltac:(cbn;tauto)) Before After).
constructor;[exact Hp|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
Qed.

Definition history_dispatch_result {G}(x y u:state 64 G) pc :=
y=leave_dispatch(dec_clock x)u pc /\
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
forall j,~cleanup_step(dec_clock x)y j.

Definition history_floor_edges :=
forall x y,live_history Live head x ->Qzf58.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,cleanup_step(dec_clock x)y j ->P y) /\
(forall pc u,let a:=frame_call_state(before_selection(dec_clock x))pc in
reached driver head frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->
state_frame y=state_frame u ->lower<clock u ->history_dispatch_result x y u pc ->P a -> ~rollback_priced_dispatch a ->
forall op:word 8,eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
driver_stack_placed a -> ~priced_stack_at a op ->P u).

Theorem history_floor_prefix:
mapped head ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->P head ->(forall a,Live a ->driver_stack_placed a) ->history_floor_edges ->
forall z,live_history Live head z ->enters_loop frame_guard z=true ->lower<clock z ->P z.
Proof.
intros M Low Before After Addr Seed Placed Steps z History On Time.
assert(Frame:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y)
by(intros x y E;exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(Frame head (initial_frames head) eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
specialize(IH Enabled ltac:(lia)).
destruct(Steps x y Previous Past Enabled Run On Time Lx (Ly On) IH)as(Child & Dispatch).
destruct(Qz2df.frame_loop_enter x Enabled)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as At.
destruct(history_iteration_results driver head _ _ (path_code _ _ (proj1 M) _ _ At)At Run)
as[(mid & fin & Site & Sel & Done & E & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ destruct(source_work_total statement_steps frame_finish_select mid)as(j & W).
apply(Child (12+j)).
exists mid,fin,j;exact(conj Sel(conj Done(conj E(conj End(conj W(conj eq_refl(or_introl eq_refl))))))).
+ set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof(Frame x a eq_refl IH)as Pa.
eapply(Frame out);[reflexivity|].
apply(beacon_live_dispatch bs pl rows n bo arr tx log buf address msg fence first low Before After a out
(path_mapped _ _ _ _ M Site) Body Pa).
intro Miss.
destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Stack:driver_stack_placed a).
{ destruct(Placed x Lx)as(ev & rec & Fr & Small & Gap & S).
exists ev,rec;exact(conj Fr(conj Small(conj Gap(startup_stack_data x a ev rec eq_refl S)))). }
destruct(classic(priced_stack_at a op))as[Price|Rest].
* exact(history_floor_priced a out op Before After (path_mapped _ _ _ _ M Site) Stack Price Fetch Body Pa).
* exact(Dispatch pc out Site Body eq_refl Time (conj eq_refl(conj Pc NC)) Pa Miss op Fetch Stack Rest).
Qed.
End PrefixFloor.
End Qz31d1.

Module Qz31d2.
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
Import Qzd80 Qze0e Qz1e81 Qz1cd1 Qz193c Qz20f7 Qz2191 Qz2172 Qzd6e Qzd77 Qz12c Qz257 Qz170b Qz200 Qz136 Qz342 Qz1719 Qz171a Qz1bc3 Qz1bc4 Qzd6c Qz9b0 Qz1ce7 Qz1210 Qz1e Qz2ef Qz150a Qzf0e Qz1d0 Qz2e74 Qz30e2 Qz31cb Qz1ba7 Qz1b21 Qzf20 Qzf Qz819 Qz15 Qza01 Qz84f Qzc81 Qz1a0 Qz1c71.
Import Qz1f6e.
Import Qz1cd5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example counter92:counter_route(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma dispatch_key_gap input ctxt s0 k s bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log.
Proof.
intros D start M Site Bs Ts J BT.
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(tail_transaction_floor input ctxt s0 k st _ s bs tx D Visit From Bs Ts BT)as(j & Fit & _ & Name).
destruct(proj1 journal_globals_fixed)as(Stable & All).
rewrite(proj2(reached_keeps_key _ _ All _ _ _ _(proj1(path_mapped _ _ _ _ M Visit))Stable From))in J.
rewrite J in Name;injection Name as <-;exact Fit.
Qed.

Theorem tload_storage_step input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_ & _ & _ & ad & low & prior & _ & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key & _).

pose proof Head as(_ & _ & _ & z & l0 & pri & _ & (r0 & ll & _ & _ & (h0 & o & rr & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Name & _) & _) & _) & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)frame_dispatch_call s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs) D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia) ltac:(lia) Call)as(_ & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch counter92 Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->sk_safe bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold tload_keep;lia|lia]. }
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).
refine(storage_rows_step s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ _ _ Step).
- intros ws item Cache Place Gaps.
pose proof(cache_slot_below_block s ws bs item Cache Place)as(_ & Span).
destruct Cache as(h & H0 & A0 & Cap & L0 & R).
pose proof(heap_fold s hp h H H0)as Eq;subst h.
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k s ws kb D Site (proj1 R) Kb))as Bottom.
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call).
* intros c len q Seg Fit;apply Mem.
-- unfold contained_word,tload_keep in *;destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof R as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(cache_regions_fit s hp ws item L0 R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros;apply Mem;[unfold tload_keep;lia|lia].
- intros h os fs hot Layout;pose proof(heap_fold s hp h H(proj1 Layout))as Eq;subst h.
refine(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp os fs hot Layout Pt A (conj(N.le_refl _)Max) _ _ Dom Byte _).
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ intros q Cell;apply W.
* exact(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
* exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
* intros K1 K2.
destruct Cell as[I|[I|[I|(r & c & len & I & Seg & Fq)]]];unfold contained_word in *;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Region:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first (block_key_address bs) 64)
by(left;apply Qze0e.active_key_region).
specialize(Away _ _ c len Region Seg);unfold segment_apart in Away;lia.
- intros addr lo inner Rows.
refine(beacon_interval_rows s t bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first lo inner Before After G J Dom Byte _ Rows).
intros top x Ptr;pose proof(heap_fold s hp top H Ptr)as Eq;subst top;exact(W x).
Qed.
End Qz31d2.

Module Qz31d3.
Import Qz274 Qzeb Qz6f.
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
Import Qz1bc8 Qz2192 Qz2193 Qz2197 Qz193c Qz2191 Qz1990 Qz20b0 Qzd77 Qz47c Qz47d Qz257 Qzb Qz170b Qz200 Qz206 Qz207 Qz203 Qz171a Qz1bc3 Qz1bc4 Qzd6c Qzf58 Qz1210 Qz70 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qza0 Qz31d1 Qz2ea5 Qz31d2 Qz1988 Qz1e3 Qzf Qzd44 Qz15 Qza01 Qz84f Qzc81 Qz1a0 Qz1c71.
Import Qz316a Qz3169 Qzf20 Qzdff Qzd81 Qz96 Qz12c Qza12 Qz819 Qzd80 Qze0e Qzd78.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma heap_interval_accounts {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
(forall b k,message_table_regions bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall top a,heap_ptr_at s top ->w2n bs<=w2n a ->w2n a+8<=w2n top ->outside_ancestor bs a ->
sk_safe bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & _ & _ & Gr & _)
Sub Dom Byte W.
change(w2n hp<=scratchStart)in Max.
refine(sparse_account_snapshot s t bs tx hp os Dom Byte Bl _ _).
- intros i J;unfold gas_cell;apply(W hp _ H);unfold outside_ancestor,sk_safe;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros q I.
destruct(proj1 Gr q (in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(Q & Clear).
split;[exact Q|];intros b k a Seg Cell.
destruct Q as(Lo & _ & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Lo Wide b k Seg)as(B & Size & End).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Key:owns(block_key_address bs)64).
{ apply Sub;left;exact(active_key_region bs pl rows n bo arr tx log builder). }
pose proof(Clear _ _ b k Pre Seg)as Low.
pose proof(Clear _ _ b k Key Seg)as Away.
unfold contained_word in Cell;unfold segment_apart in Low,Away.
change(w2n(n2w 88:word 64))with 88 in Low.
apply(W hp _ H);unfold outside_ancestor,sk_safe;lia.
Qed.

Lemma interval_accounts {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
(forall b k,message_table_regions bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=scratchStart ->outside_ancestor bs a ->
sk_safe bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros Rt Sub Dom Byte W.
refine(heap_interval_accounts s t bs pl rows n bo arr tx log builder msg fence first owns Rt Sub Dom Byte _).
destruct Rt as(hp & os & fs & ws & H & A & Max & _).
intros top a P Low End;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
change(w2n hp<=scratchStart)in Max;apply W;lia.
Qed.
End Qz31d3.

Module Qz31d4.
Import Qz2172 Qz31d3 Qz3169 Qz31cd Qza12 Qz1a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1cd1 Qz1f0d Qz1d8a Qz2118 Qz260d Qz21e1 Qz1f0f Qzd77 Qzd Qz257 Qzb Qz1cca Qz2e8 Qz200 Qz490 Qzd6c Qz483 Qz1cc3 Qz1e Qzfa Qzeb Qz1928 Qzf0e Qz1d0 Qza0 Qza1 Qz30e6 Qz31ca Qz13fd Qz1930 Qz1a68 Qzf Qz6f Qz13fe Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cells.
Context (tag:storage_pin)(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pin:=(fun x:S=>pinned_bundle tag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma pin_world_snapshot (x y:S) hp:
Pin x ->heap_ptr_at x hp ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
Qz3169.account_snapshot x y bs tx.
Proof.
intros (_ & item & address & inner & (Placed & Cache) & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _) H Dom B Keep.
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
refine(heap_interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _ RM (fun _ _ W=>W) Dom B _).
intros h a Ph Low End _ _;unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-;apply Keep;lia.
Qed.

Lemma pin_low_snapshot (x y:S):
Pin x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
Qz3169.account_snapshot x y bs tx.
Proof.
intros (_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _) Dom B Keep.
refine(interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _ RM (fun _ _ W=>W) Dom B _).
intros a _ End _ _;exact(Keep a End).
Qed.

Lemma pin_refund_snapshot (x y:S):
Pin x ->refund_path x y ->Qz3169.account_snapshot x y bs tx.
Proof.
intros Seed Path.
assert(E:memaddrs y=memaddrs x /\be y=be x).
{ clear Seed;induction Path as[u v (_ & D & B & _)|stmt u v ev rec fuel r Check M Fr St Run Flow|stmt u v r Run Keys Low|u v w A IH C J].
- exact(conj D B).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);auto.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);auto.
- exact(conj(eq_trans(proj1 J)(proj1 IH))(eq_trans(proj2 J)(proj2 IH))). }
exact(pin_low_snapshot x y Seed (proj1 E)(proj2 E)(refund_below_scratch x y Path)).
Qed.
End Cells.
End Qz31d4.

Module Qz31d5.
Import Qz31d4 Qz3169.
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
Import Qz2482 Qz251e Qz1a70 Qz2521 Qz1d89 Qz218e Qzd77 Qz12c Qzd Qzb Qz33d Qz96 Qz136 Qz1b23 Qzd9f Qzd6c Qz1e Qz1ac2 Qz1d0 Qz1a8b Qz30e6 Qz31ca Qzf Qzdfe Qz18b3 Qz9b.
Import Qz31ce Qz31cd Qza12 Qz31cc Qz1cd5 Qz21cc.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma bundle_heap_frame (x y:T) bs pl rows n bo arr tx log buf msg fence first ws kb X hp stop:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
table_heap_frame x y hp stop ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT F Keys (R & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Saved).
pose proof F as[H T0 Al Span _ _ D B W].
split;[exact(owning_heap_frame x y bs tx msg fence first X hp stop R F)|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- exact(cache_heap_step x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp stop
Placed Prefix H T0 Al Span Keys D B W).
- refine(rows_heap_step x y hp stop bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (pin_floor tx cacheTag) L Rows F _ BL LT).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
Qed.

Definition publish_storage (en:T) child message bs pl rows n bo arr tx log buf msg fence first ws kb X:=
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
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot x y bs tx.

Lemma returned_deposit_bundle (en mid:T) child message bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped en ->active_child en child ->frame_record child ->caller_table_links en ->
returned_deposit en en mid child message ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
publish_storage en child message bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx.
Proof.
intros BL LT M A Fr Links Ret Seed Publish.
pose proof(proj1 Seed)as R.
pose proof R as(hp & os & fs & warm & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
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
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
pose proof(bundle_heap_frame en x bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
destruct(Publish x y rv hp len key At Step Mx Ax (proj2 Safe (strlit "scratch_ptr") ltac:(cbn;tauto)) Zero Code Len Addr Cell Msg Small Bound Pass
(payment_runtime_frame en x bs tx msg fence first X _ _ R Step Links) Body Sx)as(ws1 & kb1 & Sy & Sxy).
exists ws1,kb1;split.
2:{ refine(account_snapshot_trans en x mid bs tx _
(account_snapshot_trans x y mid bs tx Sxy
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X y mid Sy D B
(fun a _=>f_equal (fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
destruct Step as[Ptr P Alx Span Bs Ts Dx Bx W0].
exact(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X en x _ Seed Ptr Dx Bx
(fun a _=>W0 a)). }
refine(pinned_operand cacheTag y mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X BL LT _ Sy).
exact(conj(f_equal snd MG)(conj D(conj B(fun a _=>f_equal (fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
Qed.
End TrackCache.
End Qz31d5.

Module Qz31d6.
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
Import Qzd80 Qz1cd5 Qz2594 Qz2118 Qz2172 Qzd77 Qz170b Qzd6c Qz281 Qz1ce7 Qz1210 Qz150a Qz30e6 Qz15d0 Qzdff Qzf20 Qzf Qz819 Qz1a0 Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table evaluate.
Import ListNotations.

Lemma larger_heap_same_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:
w2n h<=w2n top ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Grow (H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
(Pt & Al & Max & Bl & Tx & Fence & Msg & Top & Bs & Ts & Ot & Rt & Wt & Gt & Unique & _)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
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
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len I;specialize(Bounds' b len I);lia. }
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Lemma world_bundle (x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem
(RT & item & address & items & (Placed & Cache) & Gaps & Loc & High & Rows & Sep).
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & Apart).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
assert(Post:runtime_lookup_layout z bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Lay T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split;[exact(larger_heap_same_rows x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm X (proj1 Span) Lay Post RT)|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
pose proof(heap_fold x hp h P H)as E;subst h.
split.
+ exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(cache_regions_frame x z hp stop ws item Ready (proj1 Span) (Keys (strlit "ws")ltac:(cbn;tauto)) D B0 _).
intros b len a R C.
destruct(cache_regions_fit x hp ws item Base Ready b len R)as(_ & _ & End).
unfold contained_word in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(instance_segment_after_header x hp item Re b len Seg);lia.
+ refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;exact(conj Post Apart).
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(fresh_row_frame x z bs pl rows n bo arr tx first log _ address builder msg fence first (pin_floor tx cacheTag) hp old fresh warm items
Rows Lay After D B0 _ Bs Ts _ (ex_intro _ stop(conj T(conj Al Span)))).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[Tx|[M|(r & b & len & I & Seg & Cell)]]]|J];apply Mem;
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End TrackCache.
End Qz31d6.

Module Qz31d7.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz1f5c Qz2146 Qz2118 Qz2350 Qz9cc Qz12c Qzd Qz257 Qzb Qz2e83 Qz45e Qz200 Qz26 Qz1e Qz95b Qz1abf Qz1abb Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz1a0 Qz1ccd.
Import Qz8a6 Qz9f8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem root_optional_cache input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz15.entry_call start main sys ->
reached main sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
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
pose proof Placed as(l & r & Min & tab & _ & _ & _ & _ & Slot & Below & _).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold Qz12c.gas_cell in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz26.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(Origin after_block_read en
(Qz1e3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O ws s t).
{ destruct Mode as[(Kp & Kb)|(Kp & Kb)].
- exact(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen (function_body guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done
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

Theorem dispatch_optional_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys.
exact(root_optional_cache input ctxt initial k frame_dispatch_call sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D (fun p u=>dispatch_nibble_origin input ctxt initial k sys p u D Sys) Sys).
Qed.
End Qz31d7.

Module Qz31d8.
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
Import Qz1cd0 Qz2e9 Qz2c1 Qz2361 Qz2147 Qz2118 Qz21ad Qz2555 Qz2359 Qz1d89 Qzd Qzb Qz2529 Qz45f Qz45e Qz1a9c Qz200 Qzd6c Qz1e Qz95b Qz1abf Qz1abb Qz1d5 Qz1ac1 Qz2ef Qz7ca Qzb1 Qz1d0 Qz130e Qza0 Qz31d7 Qzc41 Qza27 Qz205c Qz1e3 Qzf Qzafe Qz15.
Import Qz2e83 Qz257.
Import Qz8a6 Qz9f8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem root_getter_rows_placed input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first /\floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->
(account_key_phase true s tx key /\ account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Mode Addr Run Time.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (Pl & Rows);exact(conj(placed_frame_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(rows_frame_step a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
assert(ModeE:account_key_phase true en tx key /\account_block_key en bs key \/
table_resident_key_at en tx 8 20 key /\table_resident_key_at en bs 72 20 key).
{ destruct Mode as[(Phase & Block)|(Phase & Block)].
- left;exact(conj(account_key_phase_frame true s en tx key E Phase)(account_block_key_frame_k s en bs key E Block)).
- right;exact(conj(table_resident_key_frame s en tx 8 20 key E Phase)(table_resident_key_frame s en bs 72 20 key E Block)). }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place & Cache) & Rows).
split.
- exact(root_optional_cache input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Origin Sys (Qz1e3.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key ModeE (Ad _ Addr) Cache Place).
- destruct ModeE as[(Tx & Bs)|(Tx & Bs)].
+ exact(optional_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qz1e3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) Rows).
+ exact(resident_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qz1e3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) Rows). }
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
destruct Tb as((Place & Cache) & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & warm & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(cache_placed_slab b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(cache_prefix_heap_only b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span
(empty_globals b u (path_mapped _ _ _ _ Map Site) Empty) Dom By Keep). }
exact(rows_heap_step b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After).
Qed.

Theorem dispatch_getter_rows_placed input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first /\floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
let main:=frame_dispatch_call in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->
(account_key_phase true s tx key /\ account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys.
exact(root_getter_rows_placed input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb
D (fun p u=>dispatch_nibble_origin input ctxt s0 k sys p u D Sys) Map Sys).
Qed.
End Qz31d8.

Module Qz31d9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e81 Qz1518 Qzd6e Qz257 Qz45f Qz26 Qz9af Qzd6c Qzd02 Qz1e Qze13 Qz9fa Qz1dd Qz1d0 Qzd81 Qzf Qz15 Qza01 Qz84f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem attempt_table_bounds input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start initialized_attempt_tail d ->reached initialized_attempt_tail d body en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
w2n(block_key_address bs)+64<=w2n log /\storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Proof.
intros D start Visit Path R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof R as(h & old & fresh & warm & _ & _ & Limit & Positive & Tlo & Fence & Msg & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k d _ en bs tx D Visit Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & (Fixed & CK)).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(initialized_tail_journal start d M (Qz45f.declaration_base _ _ _ D) Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
destruct(Qzd02.initialized_block_key_address input ctxt s0 k d D Visit)as(base & BG & K).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Path)),BG in B.
injection B as ->.
destruct initialized_tail_checked as(_ & _ & _ & _ & StableKey & Keeps & _).
pose proof(block_key_above_record bs ltac:(lia)).
split;[exact Low|]. split;[split;lia|]. split;[rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs StableKey Path));exact K|].
split;[lia|]. split;[exact High|].
rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
End Qz31d9.

Module Qz31da.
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
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem attempt_nonce_bundle sel ws kb input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz15.entry_call boot initialized_attempt_tail d ->reached initialized_attempt_tail d nonce s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Root)as C.
assert(Origin:forall p u,reached initialized_attempt_tail d p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt initial k d D Root). }
pose proof Seed as(_ & i0 & a0 & l0 & (_ & (h0 & _ & _ & _ & _ & (Ws & _)) & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ d _ s C (proj2 ws_pointer_after_init) Rd))in Ws.
destruct(initialized_attempt_witness_cache input ctxt initial k d D Root)
as(h_init & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct(attempt_table_bounds input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd (proj1 I) J)as(High & Order & _ & Before & After & _).
pose proof(indexed_transfer_lookup s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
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
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
split;[exact(Keep sel RT)|].
pose proof(indexed_transfer_lookup g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca /\ account_block_key g bs ca \/
table_resident_key_at g tx 8 20 ca /\table_resident_key_at g bs 72 20 ca).
{ destruct(readable_key_reads bs tx msg fence first g ca Kg (proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(key_facts_of_lookup g bs tx ca (proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(root_getter_rows_placed input ctxt initial k lower initialized_attempt_tail d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items ca val ws item kb
D Origin Map Root (reached_trans _ _ _ _ _ _ Rd At) U P (conj Place Rows) Before After Floor Work Mode Arg Get ltac:(lia))as(Post & Next).
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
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
{ destruct(proj1 journal_globals_fixed)as(StableJ & JK).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(reached_keeps_key _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(attempt_table_bounds input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)
as(_ & _ & Buf & _ & _ & Cap).
assert(Bu:pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(world_bundle cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
assert(ReadTx:separated_account_commit_key tx ca \/created_key u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm & Idx & Floors & All).
destruct(transfer_early_commit u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At) Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_ & _ & _ & _ & Move & _ & Early).
split;[exact(Move sel RT)|].
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(cache_slot_below_block u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(commit_layout_local bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) boot u last v ca inner ws item kb
Map (reached_trans _ _ _ _ _ _ Root Path) Base Span Gap Order High After New Buf Rows Cache A Ku Body)as(Rend & Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(cache_placed_slab u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.



End TrackCache.
End Qz31da.

Module Qz31db.
Import Qz1723.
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
Import Qzd80 Qz12c Qzd Qzb Qz1734 Qz96 Qz1e Qz316a Qz3169 Qze00 Qzf12 Qzdff Qzd81 Qzf Qz819 Qza12 Qz848 Qzd7b Qz89e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* Journal writers update one transaction table. Its siblings need the
   original node words even if insertion relocates the destination. *)
Lemma nonblock_mutation_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (access:bool) sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp (if access then message_access_rows else tx_rows) ->
gas_cell s (if access then msg else tx)(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Qz3169.account_snapshot s t bs tx.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Sp Field M T Body.
assert(Binding:exists item,List.In item(fresh++warm) /\tab=table_address item).
{ destruct access.
- destruct(row_binding_member _ _ _ _ sp Warm Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
exists item;split;[apply in_or_app;right;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0.
- destruct(row_binding_member _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
exists item;split;[apply in_or_app;left;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0. }
destruct Binding as(item & It & ->).
assert(In:List.In item((old++fresh)++warm))by(rewrite <-app_assoc;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s /\be t=be s /\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,instance_segments item c k ->segment_apart b len c k) ->
contained_word b len a ->memory t a=memory s a).
{ destruct Body as[(key & value & K & V & Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:apart_from (fun x n=>x=b /\n=len) item).
{ intros x nn c k (-> & ->);apply Apart. }
exact(reusable_set_segment s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(apart_as_segments _ _)A b len (conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(runtime_delete_writes s t item hp ret Ready(proj1 M)T Run).
intros(c & k & Seg & C);pose proof(Apart c k Seg);unfold contained_word,segment_apart in *;lia. }
destruct Effect as(D & B & Keep).
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>proj2(proj1 Group item In)b len c k Ob) Cell). }

refine(kept_account_snapshot s t bs tx hp old D B Block _ _).
- intros i J;unfold gas_cell;apply(Owned bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
assert(Ne:table_address item<>table_address r).
{ rewrite <-app_assoc in ND;exact(not_eq_sym(distinct_parts old (fresh++warm) r item ND Old It)). }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma tx_mutation_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Qz3169.account_snapshot s t bs tx.
Proof.
exact(nonblock_mutation_snapshot s t bs pl rows n bo arr tx log builder msg fence first false sp tab ret).
Qed.
End Qz31db.

Module Qz31dc.
Import Qz31db Qz3169.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz9a8 Qzd80 Qz84d Qz12c Qzd Qzb Qz96 Qz1bd Qz1e Qzb0 Qzf2c Qza0 Qzd81 Qzf Qz819 Qza12 Qz848 Qz1a0 Qzd7b Qz89e Qze32 Qz9b.

Open Scope N_scope.

Import Qz116e Qz1181.

Theorem transaction_read_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row tx_rows ->mapped s ->has_word s(strlit name)key ->
evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->Qz3169.account_snapshot s t bs tx.
Proof.
intros G Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first row _ rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G) Member SlotE Me T _).
left;exists key,(n2w 1);auto.
Qed.
End Qz31dc.

Module Qz31dd.
Import Qz1a71 Qz1615.
Import Qzdff.
Import Qzd.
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
Import lemmas.
Import extra.
Import Qzc42 Qz84d Qz12c Qz96 Qz2ab8 Qzc45 Qza0 Qzf0f Qz1723 Qzd81 Qzf Qz2a34 Qz819 Qza12 Qz166b Qz268d Qz848 Qz89e Qz145a.
Import Qz315e Qz315f Qz3169 Qzd80 Qzf96 Qzf95 Qze32 Qzf12 Qz1a0 Qza0c Qzd7b Qz1e Qzb Qz1d0 Qze35 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Only the read mark can move. Every other block row is a peer,
   even when this operation allocates a new backing array. *)
Lemma block_set_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->gas_cell s bs 72=Word(table_address r) ->truncate_row s hp r ->
(supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) \/ resident_read_key hp r key) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qz3169.account_snapshot s t bs tx.
Proof.
intros (h & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & _ & Group & ND & Bounds)
Ptr Slot Tr Rel M T K V Run.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(gas_cell s bs 72=Word(table_address q))in Field.
rewrite Slot in Field;injection Field as Addr.
assert(InQ:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=q)by exact(reusable_address_unique s hp hp r q (proj1 Tr)(proj1(proj1 Group q InQ))Addr).
subst q.
assert(Keep:forall b k a,message_table_regions bs pl rows n bo arr tx log builder fence first b k ->
contained_word b k a ->memory t a=memory s a).
{ intros b k a Own Cell;destruct(Bounds b k Own)as(Low & Size & End).
exact(reusable_set_segment s t hp r key value ret (proj1 Tr) Ptr Lim M T K V Run b k a Low Size End
(proj1(apart_as_segments _ _)(proj2(proj1 Group r InQ))b k Own)Cell). }
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
split.
- refine(block_snapshot_kept s t bs tx hp old fresh warm Bl Tx
(fun item J=>proj1(proj1 Group item (in_or_app _ _ _(or_introl J)))) ND Fit _).
intros b k a [(-> & ->)|[(-> & ->)|(item & J & Ne & _ & Seg)]] Cell.
+ apply(Keep bs 80);[left;left;left;auto|exact Cell].
+ apply(Keep tx 72);[left;right;auto|exact Cell].
+ change(table_address item<>theWord(gas_cell s bs 72))in Ne;rewrite Slot in Ne.
assert(A:List.In item((old++fresh)++warm))by(apply in_or_app;now left).
destruct(proj1(proj1 Group item A))as(Base & _ & Str & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Str b k Seg)as(Low & Size & End).
apply(reusable_set_segment s t hp r key value ret (proj1 Tr) Ptr Lim M T K V Run b k a Low Size End);[|exact Cell].
exact(proj1(apart_as_segments _ _)(proj2 Group r item InQ A (not_eq_sym Ne))b k Seg).
- assert(Field:gas_cell t bs 72=Word(table_address r)).
{ rewrite <-Slot;unfold gas_cell;apply(Keep bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Shape:truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order)).
{ destruct Rel as[Public|Resident].
- exact(public_set_supported_key s t hp r key (Word value) ret Tr Ptr Al Lim Public M T K V Run).
- exact(resident_query_truncate_result s t hp r key value ret Tr Ptr Al Lim Resident M T K V Run). }
destruct Shape
as[Same|(ns & ord & stop & _ & _ & Grown)].
+ exact(mark_step_growth s t bs tx hp hp r r (proj1 Tr) Slot (proj1 Same) Field ltac:(lia) eq_refl (or_introl eq_refl)).
+ exact(mark_step_growth s t bs tx hp stop r (relocated_row r hp ns ord) (proj1 Tr) Slot (proj1 Grown) Field ltac:(lia) eq_refl (or_intror(N.le_refl _))).
Qed.
End Qz31dd.

Module Qz31de.
Import Qz205c Qz1a71.
Import Qza0c.
Import Qz1bd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz9a8 Qz2c1 Qz9cc Qzd Qzb Qz1183 Qz1184 Qz116e Qz1e Qz1abb Qzea8 Qz2ef Qzf2c Qzd0f Qz1d0 Qza0 Qzd81 Qzf Qz848 Qz1182 Qz9b.

Open Scope N_scope.

Import Qz31dd Qz31dc Qz3169 Qz1abf Qz9a9 Qz96 Qze32 Qzf95 Qz1180 Qza12 Qz819 Qz12c Qzd80 Qz89e Qz1a0.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table guestAst.

Lemma mark_block_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
(account_block_key s bs key \/table_resident_key_at s bs 72 20 key) ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Qz3169.account_snapshot s t bs tx.
Proof.
intros Tables Phase M K Run.
assert(Ready:exists hp item,heap_ptr_at s hp /\leaf_table_slot s bs 72(table_address item) /\
truncate_row s hp item /\ (supported_set_key(table_address item)(array_order(table_arrays_at item))
(array_capacity(table_arrays_at item))key hp(table_bytes item) \/resident_read_key hp item key)).
{ destruct Phase as[Phase|(hp & item & P & S & R & Size & Rel)].
2:{ exists hp,item;exact(conj P(conj S(conj R(or_intror Rel)))). }
destruct Phase as[((hp & item & P & S & R & Size) & Above & Fit)|(hp & item & P & S & R & Size & Rel)].
- exists hp,item;split;[exact P|split;[exact S|split;[exact R|left;right;rewrite Size;auto]]].
- exists hp,item;exact(conj P(conj S(conj R(or_introl(or_introl Rel))))). }
destruct Ready as(hp & item & Ptr & Slot & Row & Rel).
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _).
exact(block_set_snapshot en fin bs pl rows n bo arr tx log builder msg fence first hp item key (n2w 1) rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables) Pe Field
(truncate_row_frame s en hp item Entry Row) Rel Me T Key V Body).
Qed.

Theorem lookup_snapshot {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qz3169.account_snapshot x y bs tx) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Qz3169.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(account_snapshot_frame s s t bs tx Frame(account_snapshot_start s bs tx)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(ProofBatch0080.Qz1abf.account_block_key_frame s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
refine(account_snapshot_frame s done_ t bs tx Exit _).
refine(account_snapshot_trans s before done_ bs tx _ (Witness before done_ ret AtWitness Tb Read)).
refine(account_snapshot_frame s marked before bs tx Next _).
refine(account_snapshot_trans s mark marked bs tx
(account_snapshot_frame s s mark bs tx Entry(account_snapshot_start s bs tx)) _).
exact(mark_block_snapshot mark marked bs pl rows n bo arr tx log builder msg fence first key value
Tm (or_introl(ProofBatch0080.Qz1abf.account_block_key_frame s mark bs key Entry Phase)) Mm Key Write).
Qed.

Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Theorem optional_snapshot {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qz3169.account_snapshot x y bs tx) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Qz3169.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(ProofBatch0080.Qz1abf.account_mark_keeps_block_key s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
pose proof(transaction_read_snapshot s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables (or_introl eq_refl) Ms Addr Mark)as Su.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(account_snapshot_frame s u t bs tx Same Su).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
pose proof(ProofBatch0080.Qz1abf.account_mark_keeps_block_key mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (ProofBatch0080.Qz1abf.account_block_key_frame u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
refine(account_snapshot_frame s last t bs tx Exit _).
refine(account_snapshot_trans s marked last bs tx _
(lookup_snapshot root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)).
refine(account_snapshot_trans s mark marked bs tx (account_snapshot_frame s u mark bs tx Entry Su) _).
exact(transaction_read_snapshot mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Rm (or_introl eq_refl) Mm AddrM MarkM).
Qed.
End Qz31de.

Module Qz31df.
Import Qz234e Qz205c Qz31dc Qz848 Qz2276 Qz2448 Qz11a8.
Import Qz1a0.
Import Qz31de Qz31d3 Qz3169 Qzd80 Qz96 Qzf2c Qz9cc.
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
Import Qz1cd0 Qz21a0 Qz2145 Qz1f17 Qzd Qzb Qz45e Qz1a9c Qz26 Qzd6c Qz1886 Qz1e Qz95b Qz1abf Qz1abb Qz1ac1 Qz2ef Qz7ca Qz1d0 Qz1e3 Qzdff Qzd81 Qz1199 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem get_account_snapshot_mode input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
Qz3169.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Key Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(All:R t /\Qz3169.account_snapshot s t bs tx).
2:{ exact(proj2 All). }
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>R u /\Qz3169.account_snapshot s u bs tx)
D Visit(reached_root _ _)(conj RM(account_snapshot_start s bs tx)) _ _ _ _ Run).
- intros u v E (A & B);exact(conj(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E A)
(account_snapshot_frame s u v bs tx E B)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (A & Snap) Fr.
split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|].
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(account_snapshot_trans s u v bs tx Snap
(heap_interval_accounts u v bs pl rows n bo arr tx log builder msg fence first owns A (fun _ _ W=>W) Dom Byte _)).
intros top addr Ptr _ End _ _;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr End).
- intros en last v At Fr Ad (A & Snap) Opt.
assert(Witness:forall x y rv,reached (function_body guestFn_get_account) s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y /\Qz3169.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)|].
refine(heap_interval_accounts x y bs pl rows n bo arr tx log builder msg fence first owns Rm (fun _ _ W=>W) Dom Be _).
intros top addr Ptr Low End _ _;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr Low End). }
destruct Key as[(Kp & Kb)|Resident].
2:{ refine(resident_optional bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>Qz3169.account_snapshot s z bs tx) _ _ _ _ en last key v At A
(table_resident_key_frame s en tx 8 20 key Fr (proj1 Resident))
(table_resident_key_frame s en bs 72 20 key Fr (proj2 Resident)) (Ad key Ka) Opt Snap).
- intros x y _ E Old;exact(account_snapshot_frame s x y bs tx E Old).
- intros x y addr Rx _ Mx _ Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(transaction_read_snapshot x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx (or_introl eq_refl) Mx Bind Write)).
- intros x y addr rv Rx _ Mx B Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(mark_block_snapshot x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx (or_intror B) Mx Bind Write)).
- intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry & Sxy).
exact(conj Ry(account_snapshot_trans s x y bs tx Old Sxy)). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(account_block_key_frame_k s en bs key Fr Kb)as Block.
split.
+ exact(returning_optional_account_tables _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block (Ad key Ka)
(fun x y rv W Q E=>proj1(Witness x y rv W Q E)) Opt).
+ exact(account_snapshot_trans s en last bs tx Snap
(optional_snapshot _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block (Ad key Ka)
(fun x y rv W Q E=>proj2(Witness x y rv W Q E)) Opt)).
Qed.

Theorem get_account_snapshot input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_key bs tx msg fence first s key ->has_word s(strlit "addr")key ->
Qz3169.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge Ix key Key Ka.
refine(get_account_snapshot_mode input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge (proj1 Ix) key _ Ka).
destruct(readable_key_reads bs tx msg fence first s key Key (proj2(proj2 Ix)))as[Sep|Resident];[left|now right].
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
exact(key_facts_of_lookup s bs tx key (proj2(proj2 Ix))Mode).
Qed.
End Qz31df.

Module Qz31e0.
Import Qz31df Qz31d4 Qz3169 Qz31de.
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
Import Qzd80 Qz2367 Qz236c Qz236a Qz236d Qz236e Qz2639 Qz2118 Qz1a70 Qz2372 Qz265b Qz2376 Qz2371 Qz2172 Qz1ac6 Qzd77 Qzd Qzb Qz2e83 Qz45e Qz200 Qzd9f Qz26 Qzd6c Qz11a8 Qz2ef2 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qz130e Qzf2c Qza0 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qzf8b Qz15 Qz1a0.
Import Qz8a6 Qz9f8.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem checks_bundle sel ws kb main sys input ctxt s0 k (s t:S) sp key ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz15.entry_call start main sys ->reached main sys deploy_checks s ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros D start builder Origin Sys Visit Work Before After U P Run Low Sp Floor Sponge Key Bk Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ split;[|exact(account_snapshot_frame s s t bs tx Eq(account_snapshot_start s bs tx))]. exact(pinned_frame cacheTag s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Seed). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(table_resident_key_frame s x bs 72 20 key Ex Bk)as Bx.
pose proof(deploy_mark_indexes x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(lookup_indexes_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(Origin _ a (reached_trans _ _ _ _ _ _ Visit Ra))Nib)as Now.
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & warm2 & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold heap_ptr_at in H,HH;rewrite H in HH;injection HH as <-.
destruct(pinned_frame cacheTag s x bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Ex Seed)
as(RT & item & address & items & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
destruct(cache_slot_below_block x ws bs item (proj1 Prefix) Placed)as(LowWs & Top).
assert(Mid:pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ split.
- set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/sel b len).
pose proof(join_reservations x bs tx msg fence first O sel R RT)as Joined.
destruct(deploy_mark_layout x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)
ltac:(left;left;right;split;reflexivity) ltac:(left;right;split;reflexivity))as(Y & _).
exact(runtime_subset y bs tx msg fence first sel Both Y(fun _ _ I=>or_intror I)).
- exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros cell A;apply(deploy_mark_band ws x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark LowWs Top cell);lia.
+ exact(deploy_mark_cache x y key r bs pl rows n bo arr tx log builder msg fence first ws item kb Mx R Bx Kx Mark Prefix).
+ exact(deploy_mark_rows x y key r bs pl rows n bo arr tx log builder msg fence first first (n2w 0) address (pin_floor tx cacheTag) items Mx R Bx Kx Mark Before After Rows). }
destruct(root_window input ctxt s0 k a b lower ws hp nib sp sp q D Root U P ltac:(lia) Ha Align ltac:(lia)
Front Now Below Read Floor (N.le_refl _) Spa)as(stop & Out).
destruct Out as[H0 H1 Al0 Span Keys Dom Byte Keep _].
split.
2:{ pose proof(account_snapshot_trans s x y bs tx (account_snapshot_frame s s x bs tx Ex (account_snapshot_start s bs tx))
(mark_block_snapshot x y bs pl rows n bo arr tx log builder msg fence first key r R (or_intror Bx) Mx Kx Mark))as Sy.
exact(account_snapshot_frame s b t bs tx Et(account_snapshot_trans s a b bs tx
(account_snapshot_frame s y a bs tx Ea Sy)
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel a b hp
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid) H0 Dom Byte Keep))). }
apply(pinned_frame cacheTag b t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Et).
refine(world_bundle cacheTag a b hp stop bs pl rows n bo arr tx log buf msg fence first ws kb sel H0 H1 Al0 Span Dom Byte _ Before After Keep
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)).
intros name N;apply Keys;unfold window_keys;cbn[List.map List.In]in N|-*;tauto.
Qed.
End TrackCache.
End Qz31e0.

Module Qz31e1.
Import Qz3169 Qz31d4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzef2 Qzeec Qz505 Qz2629 Qzd77 Qz1bd7 Qze14 Qzd Qz972 Qz258 Qzb Qz2e89 Qz136 Qz9d Qz9c Qz2da Qz1c4c Qzd6c Qz1cc2 Qz1cc0 Qz487 Qz1974 Qz1f42 Qz1f41 Qz1f44 Qz1c2f Qz1e Qz49e Qzee9 Qz2ef Qz4a8 Qz30f Qz489 Qza1 Qz30af Qz30b7 Qz30b9 Qz2fe9 Qz30e6 Qz31ca Qz31d6 Qz4a1 Qz1248 Qzf Qz1029 Qz13fe Qz1a0 Qz1e2 Qzc7 Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_stack_keys:
forallb(fun k=>forallb(preserves_key k 7)effect_helpers)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Bundle:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Definition creation_registered (x:S):=Live x /\Bundle x /\account_snapshot a x bs tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma creation_registered_local (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
creation_registered x ->qbb o ev rec z ->creation_registered z.
Proof.
intros Fr Gap G D B Keep (L & Ix & Snap) Iz.
split;[exact(creation_live_local a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
split.
2:{ refine(account_snapshot_trans a x z bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Ix D B _)).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia]. }
refine(pinned_operand cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (conj G(conj D(conj B _))) Ix).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia].
Qed.

Lemma creation_registered_data (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->creation_registered x ->creation_registered z.
Proof.
intros Fr Gap E D B L.
exact(creation_registered_local x z Fr Gap (f_equal snd E:globals z=globals x) D B
(fun q _=>f_equal (fun m=>m q)(f_equal fst E:memory z=memory x)) L (qbb_data o x z ev rec E (proj1(proj1 L)))).
Qed.

Lemma creation_registered_store (x z:S) dst val r:
frame_record ev ->w2n rec+104<=w2n ev ->slot_write[64;72;184]dst val=true ->
creation_registered x ->evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->creation_registered z.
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
refine(creation_registered_local x z Fe Gap (proj2(store_keeps_bindings _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In refund_frame_fields]in In|-*;tauto.
Qed.

Lemma creation_registered_clear (x z:S) r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->creation_registered x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->creation_registered z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(retclear_light_r x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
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
lazymatch type of Iz with qbb _ _ _ ?y=>refine(creation_registered_local x y Fe Gap G D B _ L Iz) end.
intros q Free;apply Keep;intros i I;apply Free;cbn[refund_frame_fields List.In]in I|-*;tauto.
Qed.
Lemma creation_registered_gas root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
calls_here site f args ->preserves_invocation root h creation_registered site f args.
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
refine(creation_registered_local x z Fr Gap
(charge_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ state_charge_leaves r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q (Free q H)).
- pose proof(credit_inv_light root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_registered_local x z Fr Gap
(credit_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ [strlit "min"] r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q (Free q H)).
Qed.

Lemma creation_registered_stack root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
stack_effect f=true ->calls_here site f args ->preserves_invocation root h creation_registered site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At (L & BundleX & Snap) Enter Run Flow.
split;[exact(creation_stack_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(stack_call_catalog_observation root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof BundleX as((hp & _ & _ & _ & Ptr & Al & Max & _) & _).
assert(Pt:heap_ptr_at z hp).
{ unfold heap_ptr_at;rewrite(Keys (strlit "heap_ptr") ltac:(vm_compute;tauto));exact Ptr. }
split.
2:{ refine(account_snapshot_trans a x z bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z hp BundleX Ptr D B _)).
intros q _ End;apply Low;change(w2n heap_limit)with scratchStart in Max;lia. }
refine(world_bundle cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al
(conj(N.le_refl _)Max)D B _ Before After _ BundleX).
- intros key I.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & _ & Found & _);rewrite(proj1 Mx)in Found.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))((proj1(forallb_forall _ _))creation_stack_keys key I) f(effect_member f Check))
vs p ls rt Found (set_locals ls(dec_clock x)) z r (proj1 Mx) Run).
- intros q _ End;apply Low;change(w2n heap_limit)with scratchStart in Max;lia.
Qed.
Lemma creation_checked_registered (s t:S) stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->creation_registered s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s creation_registered site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->creation_registered t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>creation_registered_data x z Fe Gap)as T.
refine(mapped_lexical_check stmt s creation_registered (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p)
(writes_or_reads(create_direct writers)) M (fun x z _=>T x z) _ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(creation_registered_clear x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(creation_registered_store x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_registered f Ar T M site args Here). }
unfold create_direct in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply lexical_invocation_from_reached.
exact(creation_registered_stack stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_registered _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply lexical_invocation_from_reached.
exact(creation_registered_gas stmt s site f args M Fe Gap (or_introl Cg) Here).
+ apply bool_decide_spec in Credit;apply lexical_invocation_from_reached.
exact(creation_registered_gas stmt s site f args M Fe Gap (or_intror Credit) Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End TrackCache.
End Qz31e1.

Module Qz31e2.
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
Import Qzd80 Qz234e Qz9cc Qzd Qzb Qz45e Qz26 Qz1886 Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz31d3 Qz31de Qz31dc Qz3169 Qz205c Qz1e3 Qzd81 Qz1199 Qzf Qz15 Qz848 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem read_optional_snapshot input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key /\ account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->
has_word s(strlit "addr")key ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
Qz3169.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Mode Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Witness:forall x y rv,reached (function_body guestFn_get_account_optional) s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y /\Qz3169.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)|].
refine(heap_interval_accounts x y bs pl rows n bo arr tx log builder msg fence first owns Rm (fun _ _ W=>W) Dom Be _).
intros top addr Ptr Low End _ _;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr Low End). }
destruct Mode as[(Phase & Block)|(Tx & Bl)].
- split.
+ exact(returning_optional_account_tables _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _) RM Phase Block Ka (fun x y rv W Q E=>proj1(Witness x y rv W Q E)) Run).
+ exact(optional_snapshot _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _) RM Phase Block Ka (fun x y rv W Q E=>proj2(Witness x y rv W Q E)) Run).
- refine(resident_optional bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>Qz3169.account_snapshot s z bs tx) _ _ _ _ s t key ret (reached_root _ _) RM
Tx Bl Ka Run (account_snapshot_start s bs tx)).
+ intros x y _ E Old;exact(account_snapshot_frame s x y bs tx E Old).
+ intros x y addr Rx _ Mx _ Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(transaction_read_snapshot x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx (or_introl eq_refl) Mx Bind Write)).
+ intros x y addr rv Rx _ Mx B Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(mark_block_snapshot x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx (or_intror B) Mx Bind Write)).
+ intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry & Sxy).
exact(conj Ry(account_snapshot_trans s x y bs tx Old Sxy)).
Qed.
End Qz31e2.

Module Qz31e3.
Import Qz3169 Qz31db Qz31df Qz848.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz2e9 Qz21df Qz2346 Qz2276 Qz2462 Qz2448 Qzd77 Qzd Qz1cc8 Qz2e89 Qz2f62 Qze93 Qz45e Qz200 Qz2d0 Qz136 Qz24e Qzd9f Qz26 Qzd6c Qz11a8 Qz487 Qz1f46 Qz1e Qze13 Qz1abf Qz1abb Qz2ef Qz2f2a Qz7ca Qz30f Qz1d0 Qz130e Qz2fea Qz31e1 Qz30af Qz31d8 Qz3033 Qz31cf Qz1248 Qz205c Qz1e3 Qzf Qz1029 Qz15 Qz1e2.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_sender_registered sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L & Seed & Snap) Enter Body Fl.
split;[exact(creation_sender_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_ & _ & _ & Index & _).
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
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(declaration_domain guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr /\ account_block_key c bs addr \/
table_resident_key_at c tx 8 20 addr /\table_resident_key_at c bs 72 20 addr).
{ destruct(readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(key_facts_of_lookup c bs tx addr (proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left]. }
destruct(dispatch_getter_rows_placed input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items addr rv ws item kb
Decl M0 Site Rp U P (conj Place Rows) Before After Floor Work Mode Addr Body Lz)as(Post & Next).
split.
2:{ exact(account_snapshot_trans a x z bs tx Snap(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx))
(get_account_snapshot_mode input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor (proj1 Ic) addr Mode Addr))). }
split.
+ exact(proj1(receipt_getter_packet sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr (readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic))) Addr Ic sel RT)).
+ exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Lemma creation_registered_prefix sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct (proj1 L) as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(creation_sender_registered sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End Qz31e3.

Module Qz31e4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2448 Qz2e3 Qz143a Qzdaa Qz1bd7 Qz1cc8 Qz2e89 Qz45e Qz200 Qz136 Qz24e Qzd6c Qz483 Qz1c2d Qz487 Qz1d1 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz2fea Qz31e1 Qz31e3 Qz2fe9 Qz1248 Qzf Qz15 Qz1c54.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Live:=(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).

Lemma creation_registered_stage (en:S) p mark c yes b (s t:S) r arm:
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
refine(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap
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
- exact(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap Iu (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_registered_first_cut sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest1 m /\P m /\evaluate(gc_rest1,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ h t r
(fun _=>false) M Fr Gap C1 _ (proj1(proj2 creation_pointer_checks)) _ (reached_root _ _) Run Flow).
- intros y v;exact(creation_registered_prefix cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_registered_to_nonce sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site f args,create_reads f=true ->calls_here site f args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site f args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_registered_first_cut sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct creation_pointer_checks as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 gc_rest1,m)=(v,y) ->launch_flow v ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel y).
{ intros y v;exact(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m y _ v create_reads
K (path_mapped _ _ _ _ M Visit) Fr Gap Im (Reads m Visit Im)). }
destruct(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ m last r
create_inc M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here)) Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End TrackCache.
End Qz31e4.

Module Qz31e5.
Import Qz3169 Qz31db Qz31df Qz848.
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
Import Qzd80 Qz2e9 Qz234b Qz22cc Qz2118 Qz1a70 Qz25ef Qz1f34 Qz2172 Qzd77 Qz12c Qzd Qzb Qz1cc8 Qz2f1d Qz2f1c Qz2f1e Qz17d9 Qz136 Qz24e Qzd6c Qz11a8 Qz2ef2 Qz1f46 Qz1e Qze02 Qz1abe Qz36b Qz169d Qz30f Qza0 Qz24ac Qz31e1 Qz30b6 Qz30b5 Qz31cf Qz30e6 Qz1248 Qz169b Qzf Qz819 Qza12 Qz1029 Qz848 Qz1a0 Qze32.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_bundle sel ws kb (s t:S) ev bs pl rows n bo arr tx log buf msg fence first ca:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros builder Before After M Fr Ev Link Tr K Created I Run Seed.
pose proof(proj1(creation_warm_packet sel s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run))as Pass.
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
pose proof(pinned_frame cacheTag s en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Entry Seed)
as(_ & item & address & inner & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
split.
2:{ refine(account_snapshot_frame s fin t bs tx Exit(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _)).
exact(nonblock_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 152 20 24 4) (table_address r) rv Rm (or_introl eq_refl) SlotE Me Tab
(or_introl(ex_intro _ ca(ex_intro _ (n2w 1)(conj Key(conj V SetCall)))))). }
apply(pinned_frame cacheTag fin t bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Exit).
split.
- exact(owning_state_frame t fin _ _ _ _ _ sel (eq_sym Exit)(proj1(Pass sel(proj1 Seed)))).
- exists item,address,inner;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ destruct(cache_slot_below_block en ws bs item (proj1 Prefix) Placed)as(Low & Top).
destruct(resident_warm_owned en fin bs tx msg fence first r hp ca (n2w 1) rv
(message_table_regions bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto) ltac:(left;right;auto) ltac:(right;auto)
Me Rm (or_introl SlotE) Re H Query Tab Key V SetCall)as(_ & Keep & _).
apply(cache_placed_slab en fin ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Bound End;apply(Keep (n2w 88)(w2n bs+80-88)q ltac:(left;left;do 5 right;auto));unfold Qz819.contained_word;change(w2n(n2w 88:word 64))with 88;lia.
+ exact(cache_resident_set en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4) r hp ca(n2w 1)rv
Prefix (or_introl eq_refl) SlotE Re H Al Lim Query Me Tab Key V SetCall).
+ exact(warm_query_rows en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) inner r hp ca(n2w 1)rv
Me After Rows (or_introl SlotE) Re H (or_intror Query) Tab Key V SetCall).
Qed.

Lemma creation_warm_registered sel ws kb (a e o s:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route (L & Seed & Snap) Enter Body Fl.
split;[exact(creation_warm_live a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix & Quiet & Words & Idx & Pack).
assert(E:x=s /\args=Qz234b.warm_args).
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
destruct(creation_warm_bundle sel ws kb s t ev bs pl rows n bo arr tx log buf msg fence first ca Before After M Fr Ev Link Tr K Created Idx Run Seed)as(Pin & Step).
exact(conj(pinned_frame cacheTag t z bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After (eq_sym Exit) Pin)
(account_snapshot_frame a t z bs tx (eq_sym Exit)(account_snapshot_trans a s t bs tx Snap Step))).
Qed.
End TrackCache.
End Qz31e5.

Module Qz31e6.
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
Import Qz1cd1 Qz1f0d Qz2241 Qz1d8a Qz2118 Qz21ad Qz1f0f Qz1d89 Qzd77 Qzd Qz257 Qzb Qz13db Qz2e8 Qz361 Qz37d Qz1a9c Qz200 Qz2d0 Qz136 Qzd9f Qzd6c Qz483 Qz1e Qzfa Qz2ef Qzeb Qzf0e Qz30f Qz1d0 Qza14 Qza0 Qz13fd Qz1930 Qzf Qza12 Qz1ced Qz1cee Qz1029 Qz6f Qz1a0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (ws:word 64)(item:table_instance)(L:list table_instance).
Definition destruction_state (x:state 64 F):=
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Abbreviation Step:=destruction_state.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruction_move (x y:state 64 F):operand_heap x y ->Step x ->Step y.
Proof.
intros (G & D & B & W) (Rows & Place & Cache).
split.
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+ intros;now rewrite G.
- split.
2:refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);
intros;now rewrite G.
refine(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply W;lia.
Qed.

Lemma destruction_same (x y:state 64 F):state_frame y=state_frame x ->Step x ->Step y.
Proof.
intros Eq;apply destruction_move;apply(operand_heap_frame x x y Eq);repeat split;intros;reflexivity.
Qed.






End Layout.
End Qz31e6.

Module Qz31e7.
Import Qz31e2 Qz3169 Qz31d3 Qzd80.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2e9 Qz505 Qz234b Qz22cc Qz1a70 Qz2359 Qzd77 Qzd Qzb Qz1cc8 Qz2e89 Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qze93 Qz17d9 Qz45e Qz200 Qz136 Qz24e Qz26 Qzd6c Qz11a8 Qz483 Qz2ef2 Qz1f46 Qz1e Qz95b Qz2ef Qz7ca Qz169d Qz30f Qz1d0 Qz130e Qza0 Qz30bc Qz30b4 Qz31e1 Qz31e4 Qz31e5 Qz31e6 Qz31d7 Qz31cf Qz1248 Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem created_alive_rows_placed input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\account_snapshot en z bs tx.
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
assert(Enter:Qz1d0.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz1d0.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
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
destruct(read_optional_snapshot input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge (proj1 I) target (or_intror(conj Kp Kb)) eq_refl)as(Ry & Sxy).
assert(Mid:C y).
{ destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows & Place & Cache).
split.
- exact(resident_rows input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge Before After target Kp Kb eq_refl Rows).
- exact(dispatch_optional_cache input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Layout Sponge target (or_intror(conj Kp Kb)) eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ refine(account_snapshot_trans en x _ bs tx
(account_snapshot_frame en en x bs tx eq_refl(account_snapshot_start en bs tx)) _).
refine(account_snapshot_trans x y _ bs tx Sxy _).
lazymatch goal with |- account_snapshot y ?st bs tx=>refine(account_snapshot_frame y last st bs tx eq_refl _) end.
refine(interval_accounts y _ bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Ry (fun _ _ W=>W) Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(destruction_move bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Lemma creation_alive_registered sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle & Snap) Enter Body Fl.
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
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) ca ws item items
D Site Rp U P Lz Floor Before After Work Index Addr Cx (conj Rows Place) Body)as((Next & Post) & Step).
split;[|exact(account_snapshot_trans a w z bs tx Snap
(account_snapshot_trans w en z bs tx (account_snapshot_frame w w en bs tx eq_refl(account_snapshot_start w bs tx)) Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma registered_to_deploy_sites sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_named_reads m ev bs tx msg fence first ca ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site args,calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(creation_registered_to_nonce cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(named_reads_from_sender input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(creation_warm_registered cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_registered sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End TrackCache.
End Qz31e7.

Module Qz31e8.
Import Qz31df Qz31d4 Qz3169 Qz31de.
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
Import Qz2e9 Qz234c Qz22cb Qz234b Qz22cc Qz2367 Qz1a70 Qzd77 Qzd Qzb Qz1cc8 Qz2f2c Qz2f34 Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qz17d9 Qz45e Qzda6 Qz200 Qz136 Qz1ccf Qz24e Qzd9f Qz26 Qzd6c Qz11a8 Qz483 Qz2ef2 Qz1f46 Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz36b Qz169d Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz31e0 Qz30bd Qz30c0 Qz31e1 Qz31e7 Qz31d8 Qz3033 Qz31cf Qz30e6 Qz769 Qz1248 Qzc41 Qz205c Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15.
Import Qz8a6 Qz9f8 Qz2e83.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz3169.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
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
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(root_getter_rows_placed input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items target value ws item kb
D Origin Map Sys (reached_trans _ _ _ _ _ _ Sub ReadSite) U P (conj Place Rows) Before After Sponge Work (or_intror(conj Tx Bl)) eq_refl Get ltac:(lia))as(Placed & Next).
pose proof(receipt_getter_packet sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie)as P1.
assert(Px:pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(checks_bundle cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys (reached_trans _ _ _ _ _ _ Sub Post) Work Before After U P Tail ltac:(lia) Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx Px)as(Last & Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(get_account_snapshot_mode input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge (proj1 Ie) target (or_intror(conj Tx Bl)) eq_refl)as Read.
exact(account_snapshot_frame en last z bs tx Frame(account_snapshot_trans en x last bs tx
(account_snapshot_frame en mid x bs tx eq_refl(account_snapshot_trans en e mid bs tx
(account_snapshot_frame en en e bs tx eq_refl(account_snapshot_start en bs tx)) Read)) Snap)). }
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Theorem deploy_bundle sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
exact(proj1(deploy_snapshot sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed)).
Qed.

Lemma creation_deploy_registered sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle & Snap) Enter Body Fl.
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
destruct(deploy_snapshot sel ws kb frame_dispatch_call a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D (fun p u=>dispatch_nibble_origin input ctxt s0 k a p u D Site) Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index
(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin & Step).
exact(conj Pin(account_snapshot_trans a x z bs tx Snap
(account_snapshot_trans x en z bs tx (account_snapshot_frame x x en bs tx eq_refl(account_snapshot_start x bs tx)) Step))).
Qed.

Lemma registered_to_nonce_sites sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(registered_to_deploy_sites cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_registered sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low (path_mapped _ _ _ _ M At) Fr Gap Seed Here).
Qed.
End TrackCache.
End Qz31e8.

Module Qz31e9.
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
Import Qz22cc Qz2593 Qz25c7 Qz2585 Qz2640 Qz2118 Qz2431 Qz2621 Qz2172 Qzd77 Qzd Qzb Qz2eff Qz2efe Qz200 Qz26 Qzd6c Qz1e Qz2ef Qz1d0 Qz30e6 Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_mark_bundle (s t:S) bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
evaluate(function_body guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run (R & item & address & L & (Placed & Cache) & Gap & J & High & Rows & Sep).
destruct(resident_mark_created s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_ & Move & _).
split;[exact(Move sel R)|].
destruct(mark_created_layout s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(pin_floor tx cacheTag)L ws item kb addr ret
M Before After I A K Rows Cache Run)as(Next & Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(cache_slot_below_block s ws bs item(proj1 Cache)Placed))as Base.
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(resident_mark_early s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia) Top).
Qed.



End TrackCache.
End Qz31e9.

Module Qz31ea.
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
Import Qz22cc Qz2448 Qzd77 Qzd Qzb Qz45e Qz9af Qzd6c Qz11a8 Qz8a6 Qz281 Qz1e Qze13 Qz9f8 Qz7ca Qz1d0 Qz130e Qz31da Qz31e8 Qz31e9 Qz31cd Qz30e6 Qz31d6 Qzf Qz1197 Qz15 Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordinary_world_bundle (x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb X x z Seed
(fun stamp=>world_bundle stamp x z hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X P T Al Span D B0 Keys Before After Mem))).
Qed.

Lemma ordinary_creation_mark_bundle (s t:S) bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
evaluate(function_body guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>creation_mark_bundle stamp s t bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel M Before After I A K Run))).
Qed.

Lemma ordinary_attempt_nonce_bundle sel ws kb input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz15.entry_call boot initialized_attempt_tail d ->reached initialized_attempt_tail d (function_body guestFn_increment_nonce) s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(function_body guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key R T U P Map Tbl Addr Ke Jo Sp Run End Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>attempt_nonce_bundle stamp sel ws kb input ctxt initial k d s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D R T U P Map Tbl Addr Ke Jo Sp Run End))).
Qed.

Lemma ordinary_deploy_bundle sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
store_bundle en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb sel en z Seed
(fun stamp=>deploy_bundle stamp sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look))).
Qed.
End Qz31ea.

Module Qz31eb.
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
Import Qz1f73 Qzd Qz36a Qzd6c Qz281 Qz1e Qz2df Qz1572 Qzda3 Qza0 Qz31cf Qz31d5 Qz2ec2 Qz30e2 Qz30e6 Qz31d6 Qz1e32 Qz782 Qzf Qzdfe.
Import Qz31ea.
Import Qz31cd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

(* The initial packet has no heap-backed segments. Instantiating its
   lower bound with the candidate segment itself rules out both forms. *)
Lemma root_bundle_head (head:T) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_structure(initial_frames head) ->beacon_packet_fields head ->
store_bundle head bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall ev rec tail,current_chain (initial_frames head) ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head) ((ev,rec)::tail).
Proof.
intros Before After Root Fields B ev rec tail Chain.
refine(store_bundle_exit (initial_frames head) bs pl rows n bo arr tx log buf msg fence first ((ev,rec)::tail) ws kb X (store_bundle_frame head (initial_frames head) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl B) _).
intros p r I b len Alloc.
pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Alloc);lia.
Qed.

Lemma snapshot_bundle (post launch en:T) hp bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
table_heap_frame post launch hp hp ->snapshot_cells post launch ->
state_frame en=state_frame launch ->
store_bundle post bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle en bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Frame (Gl & _) In Old.
apply(store_bundle_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After In).
refine(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb X post launch Old _)).
intros tag Seed.
exact(bundle_heap_frame tag post launch bs pl rows n bo arr tx log buf msg fence first ws kb X hp hp
Before After Frame (fun k _=>f_equal (fun g=>FLOOKUP g k) Gl) Seed).
Qed.
End Qz31eb.

Module Qz31ec.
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
Import ListNotations.

Import Qzd80 Qz1f62 Qz1cd5 Qz1cdf Qz1f5c Qz21cc Qzd77 Qz1935 Qz198f Qzd6c Qz2c4 Qz2df Qz7ca Qz1934 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qz3060 Qz2e75 Qz2ec0 Qz30e1 Qz31a3 Qz30e2 Qz3139 Qzd81 Qz1966 Qz819 Qza12 Qz15 Qz1a0 Qzc46.
Import Qz31eb Qz30e6.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* An empty registry and a cache still below the block record need no
   per-frame exclusion checks, even for nested frames. *)
Theorem storage_head_empty {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first address ws item frames:
active_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
launch_rollback_seed s tx log address ->
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
w2n bs+80<=w2n log ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames.
Proof.
intros Active Seed W Low Place Before.
pose proof(cache_regions_fit s bs ws item Low W)as Fit.
pose proof(Fit ws 40 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Bound).
destruct(seed_rollback_live_w s bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first Active ltac:(lia) (N.le_refl _) Seed)
as(hp & os & fs & ws0 & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
assert(Rt:runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)
by(exists hp,os,fs,ws0;exact Layout).
pose proof(receipt_cache_initial s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item W Low Place Rt)as Cache.
split;[exact Cache|].
assert(Old:forall u r,live_cache s u r ->forall c k,instance_segments r c k ->w2n c+k<=w2n bs).
{ intros u r C c k Seg.
pose proof Layout as(H & Al & Max & BT & TF & FM & MF & FH & _).
assert(Live:live_cache s ws item).
{ exists hp;refine(conj H(conj Al(conj Max(conj Low _)))).
exact(cache_regions_frame s s bs hp ws item W ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
pose proof(proj2(live_cache_unique s ws item u r Live C))as E.
subst r;exact(proj2(proj2(Fit c k (or_intror Seg)))). }
split;[intros u r C c k Seg;right;specialize(Old u r C c k Seg);lia|split].
- intros _ u r C p v I b len Rel c k Seg High.
pose proof Layout as(_ & _ & _ & BT & TF & FM & _).
specialize(Old u r C c k Seg);lia.
- exists address,(w2n tx),nil;split;[lia|split].
+ exists(n2w 0),nil;exact(conj J(conj Cap(conj Dir(conj Targets(conj Rt(conj Owners(conj Ext Reg))))))).
+ split;[apply pointer_floor_nil|intros h r H R (src & [] & _)].
Qed.

(* Ordinary roots may inherit a relocated cache, and some callers have
   already modified the journal. Keep their entry evidence separate. *)
Definition storage_entry {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
let s:=initial_frames head in
(exists address ws item,
active_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
launch_rollback_seed s tx log address /\
witness_storage_cache s bs ws item /\sourceBase<=w2n ws /\cache_placed s ws bs) \/
(exists (old:state 64 F) ws item kb hp oldTx oldMsg address,
live_cache old ws item /\heap_ptr_at old hp /\w2n hp<=w2n tx /\
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_placed s ws bs /\cache_record_gaps bs oldTx oldMsg item /\
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) /\
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)) \/
(exists ws kb X,store_bundle head bs pl rows n bo arr tx log buf msg fence first ws kb X) \/
storage_chains bs pl rows n bo arr tx log buf msg fence first s.
End Qz31ec.

Module Qz31ed.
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
Import Qz1bc8 Qz2192 Qz2193 Qz1cd1 Qz193c Qz20f7 Qz2172 Qzd77 Qz12c Qz257 Qz170b Qz200 Qz136 Qz1bc3 Qzd6c Qz1210 Qz1e Qz2ef Qzf0e Qz1d0 Qz30e2 Qz31cb Qz1ba7 Qz1b21 Qzf20 Qzf Qz819 Qz15 Qz1a0.
Import Qz1f6e.
Import Qz1cd5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem blockhash_storage_step input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_ & _ & _ & ad & low & prior & _ & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia) Call)
as(St & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch ancestor_counter Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B Below;apply Mem;[exact B|lia]).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).

assert(Keep:forall h os fs hot,runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first h os fs hot ->
runtime_lookup_layout t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first h os fs hot).
{ intros h os fs hot R;pose proof(heap_fold s hp h H(proj1 R))as Eq;subst h.
exact(ancestor_lookup_layout s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp os fs hot
R Pt A (conj(N.le_refl _)Max) ltac:(apply G;cbn;tauto) ltac:(apply G;cbn;tauto) Dom Byte W). }
refine(storage_rows_step s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ Keep _ Step).
- intros ws item Cache Place Gaps.
pose proof(cache_slot_below_block s ws bs item Cache Place)as(_ & Span).
destruct Cache as(h & H0 & A0 & Cap & L0 & R).
pose proof(heap_fold s hp h H H0)as Eq;subst h.
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call).
* intros c len q Seg Fit;apply W.
-- unfold contained_word,outside_ancestor in *;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(cache_regions_fit s hp ws item L0 R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros;apply W;[left|];lia.
- intros address lo inner Rows.
exact(ancestor_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner hp old fresh warm
Before After G J Dom Byte W Lay (Keep hp old fresh warm Lay) Rows).
Qed.
End Qz31ed.

Module Qz31ee.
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
Import Qz1c6f Qz1cd5 Qz20f7 Qz21cc Qzd77 Qz12c Qz1cd3 Qz1a9f Qz172c Qz1963 Qz170b Qz1935 Qz15fd Qzd6c Qz281 Qz150a Qzf0f Qz30e2 Qz1ba7 Qz1b21 Qz192c Qzdff Qzd81 Qzf20 Qza12 Qz1a0 Qz9b.
Import Qz1f6e.
Open Scope N_scope.

(* The same prior and inner row witnesses survive writes below the block.
   Reconstructing an existential history here would lose the registry gap. *)
Theorem interval_registry {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first address prior hp stop:
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
rollback_live_p t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
forall h r,heap_ptr_at t h ->reusable_instance_ready t h r ->registered_storage_table prior(table_address r) ->
reusable_instance_ready s hp r.
Proof.
intros (rn & L & N & Cap & Dir & Targets & (h & old & fresh & warm & Lay) & Hist & Ext & Cover)
Ptr Top Al Span Bs Ts J Log C Dom Byte Before After Keep.
pose proof(heap_fold s hp h Ptr(proj1 Lay))as E;subst h.
assert(W:rollback_live_w s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L hp old fresh warm)
by exact(conj N(conj Cap(conj Dir(conj Targets(conj Lay(conj Hist(conj Ext Cover))))))).
assert(Post:rollback_live_w t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L stop old fresh warm).
{ apply(rollback_w_keep s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L hp old fresh warm stop
Before After W Top Al Span Bs Ts J Log C Dom Byte).
intros b len x R (Low & End).
destruct(witness_regions_bounds s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L hp old fresh warm W b len R)as(_ & _ & Bound).
apply Keep;[|lia].
pose proof Lay as(_ & _ & _ & BT & TF & _).
destruct R as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & S)]]]];try lia.
pose proof(extended_row_above_block s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm L q b len Lay Ext I S);lia. }
destruct Post as(Nt & Ct & Dt & Tt & Lt & Ht & Et & Vt).
split.
- exists rn,L;refine(conj Nt(conj Ct(conj Dt(conj Tt(conj _(conj Ht(conj Et Vt))))))).
exists stop,old,fresh,warm;exact Lt.
- intros h r P R Reg.
destruct(Cover _ Reg)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L q Et I stop old fresh warm Lt)as(Q & _).
assert(q=r)by exact(reusable_address_unique t stop h q r Q R Eq);subst q.
exact(proj1(inner_extended_sep s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L r Ext I hp old fresh warm Lay)).
Qed.

Theorem storage_interval_step {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp base:
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
heap_ptr_at s hp ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
base<=w2n bs ->(forall ws item,live_cache s ws item ->base<=w2n ws) ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
(reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) \/
w2n hp<=w2n b) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
Ptr Kh Bs Ts Dom Byte Front Work Words Ws J L C Before After Step.
pose proof Cache as(h & H & Al & Max & BaseWs & W).
pose proof(heap_fold s hp h Ptr H)as Same;subst h.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Kh;exact Ptr).
pose proof(Work ws item Cache)as Bottom.
assert(Runtime:forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
{ intros owns Own.
apply(arith_runtime s t bs tx msg fence first owns _ base Own Tables
(or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)) Front Kh Bs Ts Dom Byte).
intros q P;pose proof(heap_fold s hp q Ptr P)as Eq;subst q;exact Words. }
pose proof(cache_regions_fit s hp ws item BaseWs W)as Fit.
assert(Live:live_cache t ws item).
{ exists hp;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(cache_regions_frame s t hp hp ws item W (N.le_refl _) Ws Dom Byte).
intros b len a Seg (Begin & End);specialize(Fit b len Seg);apply Words;[|lia].
destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof W as(_ & _ & _ & Span & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia. }
split;[exists ws,item;auto|split;[|exact Runtime]].
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(Runtime _ Tables)))).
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
destruct(interval_registry s t bs pl rows n bo arr tx log buf msg fence first address prior hp hp
R Ptr Top Al (conj(N.le_refl _)Max) Bs Ts J L C Dom Byte Before After ltac:(intros;apply Words;lia))as(Rt & Back).
exists address,lo,prior;refine(conj Low(conj Rt(conj Fl _))).
intros h r Ht Ready Registered b len c k Alloc Seg.
pose proof(Back h r Ht Ready Registered)as Rq.
pose proof Rq as(Base & Width & Wide & Contents).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide)as Bounds.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+ exact(Apart hp r Ptr Rq Registered b len c k (or_introl Old) Seg).
+ right;destruct(Bounds c k Seg)as(_ & _ & Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End Qz31ee.

Module Qz31ef.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2197 Qz1cd1 Qz1cd5 Qz193c Qz2199 Qz21cc Qz20e4 Qz20b0 Qz12c Qz257 Qz45f Qz13eb Qz13e3 Qz170b Qz200 Qz136 Qzfc5 Qz171a Qz2084 Qz1e Qzfa Qz1d0 Qz2e74 Qz30e2 Qzf Qzd44 Qze74 Qz15 Qz1a0 Qzaf Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem workspace_frame input ctxt s0 k (s t:state 64 HostMemory.HostMemory) (op:word 8) ev rec hp
bs pl rows n bo arr tx log buf msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call s ->
(read_arithmetic op \/read_memory_code s (w2n op)) ->
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->(read_memory_code s (w2n op) ->placed_frame_buffer s ev) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_dispatch_call,s)=(None,t) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall key,List.In key table_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") /\
(forall key,List.In key Qz193c.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
exists base,base<=w2n bs /\(forall ws item,live_cache s ws item ->base<=w2n ws) /\
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros D start Ms Site Kind M Arena X Buffer Fetch Fr Gap Ptr Lim Call ((ws & item & _ & (lo & hi & _ & tab & b & i & v & c & Gas & Bound & _) & Cache & _) & _).
pose proof Cache as(_ & _ & _ & _ & _ & Name & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite Gas in Slot;injection Slot as Eq;subst tab.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & kb & _ & _ & Key & _).
destruct(dispatch_witness_workspace input ctxt s0 k s ws kb D Site Name Key)as((Front & _ & (digits & Origin & Room) & _) & _).
assert(Each:forall w q,live_cache s w q ->w2n ws<=w2n w).
{ intros w q Curr;destruct(live_cache_unique s ws item w q Cache Curr)as(-> & ->);lia. }
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call)as Ws.
assert(Small:w2n ws<=w2n bs)by lia.
pose proof(executing_stack_floor s ev rec X)as Floor.
destruct Kind as[Ar|Mem].
- assert(Low:digit_workspace_before start ws).
{ intros d H;pose proof(heap_fold _ digits d Origin H)as Eq;subst d;exact Room. }
destruct(arithmetic_interval input ctxt s0 k s t op ws D Ms Site Ar Fetch Call Low
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Floor(conj Gap(proj1 X)))))))as(_ & Keys & _ & J & W).
split;[intros key I;apply Keys,in_or_app;now left|].
refine(conj Ws(conj J(ex_intro _ (w2n ws)(conj Small(conj Each _))))).
change(w2n heap_limit)with scratchStart in Lim;intros;apply W;lia.
- pose proof(keccak_ready_at_dispatch start s Ms (declaration_base guestAst _ s0 D) Site)as Rdy.
destruct(memory_read_interval input ctxt s0 k s t _ ev rec hp D Site Mem Rdy M Arena X (Buffer Mem) Fetch Fr Floor Gap Ptr Lim Call)as(_ & Keys & W).
pose proof(dispatch_counter_frame s t _ M Fetch (memory_route_counter s _ Mem) Call)as J.
refine(conj Keys(conj Ws(conj J(ex_intro _ (w2n ws)(conj Small(conj Each _)))))).
intros;apply W;lia.
Qed.
End Qz31ef.

Module Qz31f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c25 Qz1f62 Qz20e4 Qz20b0 Qzd77 Qz45f Qz13e7 Qz13e2 Qz13eb Qz1b30 Qz45e Qz200 Qz96 Qz274 Qz206 Qz207 Qz203 Qz1b20 Qzc4 Qz36a Qzd9f Qzfc5 Qz26 Qz13d6 Qzd6c Qz281 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz2ef Qz1c59 Qz7ca Qz7cd Qzeb Qz1928 Qz1c4a Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza0 Qza1 Qz3060 Qz31d2 Qz31ed Qz2eea Qz2ec4 Qz30e1 Qz2eec Qz2ec3 Qz2ec5 Qz31a3 Qz31ec Qz30e2 Qz31ee Qz31ef Qz1ba7 Qz1b21 Qz1e3 Qzf20 Qzf Qz15 Qz6f Qz352 Qz1b1f Qzaf.
Import Qz2ea5.
Import Qz30e5 Qz1f6e.
Import Qz1cd5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem protected_memory input ctxt s0 k (x a u y:S) bs pl rows n bo arr tx log buf msg fence first (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call a ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
((read_arithmetic op \/read_memory_code a (w2n op)) \/w2n op=64 \/w2n op=92) ->w2n sponge_frontier<=w2n bs ->
guest_arenas a ->(forall ev,active_child a ev ->read_memory_code a (w2n op) ->placed_frame_buffer a ev) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
(exists ws item,live_cache x ws item /\live_cache y ws item) /\
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Kind Front Arena Buffer Fetch Call Before After (Full & Old & Owned & Order & Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _) & Pack).
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l & X) & _).
assert(Ca:current_chain a ev rec tail).
{ pose proof(f_equal (@globals 64 _) Entry:globals a=globals x)as G.
unfold current_chain;rewrite G;exact(conj E(conj Cur(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Entry) Spill))). }
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(reserved_chain_mg x a bs tx msg fence first _ (f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry) R)as Ra.
destruct(packet_owner_frame x a bs tx msg fence first Entry Owned)as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & _).
pose proof(receipt_order_frame x a Entry Order)as Ord.
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(proj1 Xa)as Sx.
specialize(Buffer ev (proj1 Ca)).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Entry (Store ev rec tail Cx))as Sa.
assert(Class:(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)))by tauto.
pose proof(packet_stack_frame x a msg Entry Old)as Floor.
pose proof(fun Q=>packet_arithmetic_keeps input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns Q
D Site Class Front Buffer Arena Fetch Ma Nest Xa Ca Rt Call Floor)as Step.
destruct(Step _ (conj(chain_regions_seed a ev rec tail Ca) Ord))as(Keep & Xu & Obs & Backward & _).
pose proof(chain_regions_exit a u ev rec tail root stack Ca Nest (proj1(proj1 Xu)) Obs)as Cu.
assert(Back:reserved_chain u bs tx msg fence first ((ev,rec)::tail) ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,packet_allocations u p b len ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) /\
exists x0 y0,List.In(x0,y0)((ev,rec)::tail) /\packet_allocations a x0 b len).
{ intros _ p r I b len Rs;exact(conj Ra(Backward ev rec tail Cu p r I b len Rs)). }
assert(Both:(exists ws item,live_cache a ws item /\live_cache u ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\
(forall region,runtime_tables_owning a bs tx msg fence first region ->runtime_tables_owning u bs tx msg fence first region)).
{ destruct Kind as[Kind|[Block|Transient]].
2:{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Block in Fetch.
exact(blockhash_storage_step input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe (executing_stack_floor a ev rec Sx) Gap (proj1 Sx) Call Before After Sa Back). }
2:{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Transient in Fetch.
exact(tload_storage_step input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe (executing_stack_floor a ev rec Sx) Gap (proj1 Sx) Call Before After Sa Back). }
destruct(workspace_frame input ctxt s0 k a u op ev rec hp bs pl rows n bo arr tx log buf msg fence first _ D M Site Kind Ma Arena Sx Buffer Fetch Fe Gap Hp Hi Call Sa)
as(Keys & Ws & J & base & Low & Work & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(storage_interval_step a u bs pl rows n bo arr tx log buf msg fence first _ _ hp base Sa Hp
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto))
Dom Byte Low Work Words Ws
(J journal_key ltac:(cbn;tauto)) (J (strlit "journal") ltac:(cbn;tauto)) (J (strlit "journal_cap") ltac:(cbn;tauto))
Before After _).
intros C p r I b len Rs;left;exact(Back C p r I b len Rs). }
destruct Both as((ws & item & LiveA & LiveU) & Both).
split.
{ exists ws,item;change(live_cache(state_frame x)ws item /\live_cache(state_frame y)ws item).
rewrite <-Entry,End;exact(conj LiveA LiveU). }
exact(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs (proj1 Both)).
Qed.

Lemma protected_same start (x y:S) bs pl rows n bo arr tx log buf msg fence first:
state_frame y=state_frame x ->clock y<=clock x ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Same Time (Full & Old & Owned & Order & Store).
intros e r rest (A & B & Ch).
rewrite(f_equal(@globals 64 _)Same:globals y=globals x)in A,B.
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x y _ Same
(Store e r rest (conj A(conj B(spill_chain_memory y x e r _ (eq_sym(f_equal(@memory 64 _)Same))Ch))))).
Qed.

Definition placed_workspace (a:S)(op:word 8):=
read_arithmetic op \/w2n op=64 \/w2n op=92 \/
(read_memory_code a (w2n op) /\forall ev,active_child a ev ->placed_frame_buffer a ev).

Lemma workspace_cases a op:placed_workspace a op ->
((read_arithmetic op \/read_memory_code a (w2n op)) \/w2n op=64 \/w2n op=92) /\
(forall ev,active_child a ev ->read_memory_code a (w2n op) ->placed_frame_buffer a ev).
Proof.
unfold placed_workspace;intro H;split;[tauto|].
intros ev Act Mem.
destruct H as[Ar|[B|[T|(_ & Ready)]]];[| | |exact(Ready ev Act)].
- assert(Fit:w2n op<=9 \/w2n op=74).
{ destruct Ar as[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];lia. }
destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
Qed.

Section Prefix.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition storage_remaining (Live:S->Prop):=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->~placed_workspace a op ->storage_chains bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem memory_transitions input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start driver head ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_remaining start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At U P Front Before After Rest x y j Past On Run Next Low W Lx History Ly Old.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(classic(state_frame y=state_frame x))as[Same|Diff].
{ pose proof(protected_same start x y bs pl rows n bo arr tx log buf msg fence first Same ltac:(lia) Old)as Done.
split;intros;exact Done. }
destruct(Rest x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(placed_workspace a op))as[Placed|R].
- destruct(workspace_cases a op Placed)as(Kind & Buffer).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(consumer_arenas start x frame_loop lower M (declaration_base _ _ _ D) U P eq_refl Visit ltac:(lia))as Arena.
exact(proj2(protected_memory input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia) Kind Front Arena Buffer Fetch Call Before After Old)).
- exact(Other pc u op NC Pc Site Fetch Call End No R).
Qed.
End Qz31f0.

Module Qz31f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f62 Qz20e4 Qz20af Qzd77 Qz45e Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qzd9f Qzfc5 Qz26 Qz30c Qz13d6 Qzd6c Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qz7ca Qzeb Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1c02 Qz1d0 Qza0 Qz3060 Qz3043 Qz2ea5 Qz30e1 Qz2eec Qz31a3 Qz31ec Qz31f0 Qz1e33 Qzf Qz15 Qz6f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition storage_writer_steps (Live:state 64 F->Prop):=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->reached driver head frame_dispatch_call a ->List.In(w2n op)packet_writers ->storage_chains bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

(* Only memory handlers need the placement, and only the range-sensitive
   ones use metering. The earlier states of this very run supply the meter. *)
Definition storage_buffers (head:S) lower (Live:S->Prop):=
forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
lower<=clock x ->Live x ->live_history Live head x ->
forall a(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->read_memory_code a (w2n op) ->
forall ev,active_child a ev ->placed_frame_buffer a ev.

Theorem remaining_from_writers (start head:S) cut bs pl rows n bo arr tx log buf msg fence first Live:
mapped start ->payment_meter_origin head cut Live ->
storage_buffers head (cut+1+1) Live ->
storage_writer_steps start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live ->
storage_remaining start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros M Fuel Buff Writers x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
assert(Time:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qz2df.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head frame_dispatch_call a)
by exact(reached_iteration_dispatch _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(packet_remaining_byte a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold placed_workspace.
+ now left.
+ right;now left.
+ right;right;now left.
+ right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia) Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(payment_dispatch_ranges start a x (proj1 M) Site eq_refl
(Fuel x Past On Time History a op eq_refl LocalSite Fetch (or_introl Range))).
Qed.




(* A pre-state has strictly more clock than its successor.  This makes
   earlier packet and access sites available even for a continuing step
   which uses those sites to establish its own buffer placement. *)
End Qz31f1.

Module Qz31f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz1ae5 Qz209d Qz209e Qz252b Qzf1f Qz12c Qz1bb0 Qz17d9 Qzda6 Qz207 Qzd9f Qz30c Qz1bba Qz13d6 Qz1bc5 Qzf58 Qz70 Qz2c4 Qz2ef Qz1d0 Qz1e3 Qzd81 Qzf Qz2c8e Qz15 Qz209f Qz1bb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Reuse the driver's child rows and stack, replacing only the root tables.
   The existential message in the general driver seed need not equal msg. *)
Lemma receipt_warm_root (head:S) bs pl rows n bo arr tx log builder msg fence first :
runtime_message_tables head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,active_child head child ->child_message_links head child msg) ->
forall bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
active_warm_driver bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first head.
Proof.
intros R Links bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(ev & rec & a & b & Fr & Lo & Gap & Stack & _ & Rows & _).
exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(conj Stack(conj R(conj Rows(Links ev(proj1 Stack)))))))).
Qed.

Theorem receipt_warm_driver input ctxt s0 k lower head bs pl rows n bo arr tx log builder msg fence first :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
bb_aw_head start lower ->startup_cb start lower ->reached Qz15.entry_call start driver head ->
runtime_message_tables head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,active_child head child ->child_message_links head child msg) ->
forall pre,Qzf58.driver_prefix head pre ->enters_loop frame_guard pre=true ->lower<=clock pre ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first pre.
Proof.
intros D start Awh CB At R Links pre Past On Time.
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head pre Past));lia).
destruct(Awh head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & _).
pose proof(receipt_warm_root head _ _ _ _ _ _ _ _ _ _ _ _ R Links _ _ _ _ _ _ _ _ _ _ _ _ Seed)as Root.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_driver_startup_frame start head C0 At)as(x & y & _ & Cy & Rx & Sy & Fr).
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first head y (eq_sym Fr) Root)as Ly.
destruct(CB x y Rx Sy ltac:(lia) bs pl rows n bo arr tx log builder msg fence first Ly head At Fr Th)as(Fin & Oth).
apply(active_warm_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock pre) pre eq_refl).
refine(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh Root Fin _ pre Past On Time).
intros s t op At' Fetch Res Run Low L.
pose proof(reached_trans _ _ _ _ _ _ At At')as Site.
destruct(classic(w2n op=231 \/w2n op=232))as[Sw|Nsw].
{ exact(extended_swap_active_warm s t(w2n op)_ _ _ _ _ _ _ _ _ _ _ _ Sw Fetch(path_mapped _ _ _ _ Mh At')L Run). }
destruct(classic(List.In(w2n op)arithmetic_warm_bytes))as[Ar|Nar].
{ exact(initialized_arithmetic_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site Ar Fetch L Run). }
destruct(N.eq_dec(w2n op)92)as[E|N92].
{ exact(initialized_tload_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)64)as[E|N64].
{ exact(leaf64 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)74)as[E|N74].
{ exact(leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)8)as[E|N8].
{ exact(leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
apply(Oth s t op At' Fetch);[|exact Res|exact Run|exact Low|exact L].
pose proof(warm_residual_member s op Res)as R0.
apply in_after_addmod;[exact R0| | |rewrite N2Nat.id;exact Nar|rewrite N2Nat.id;exact N92|rewrite N2Nat.id;exact N64|rewrite N2Nat.id;exact N74|rewrite N2Nat.id;exact N8];
intro E;apply Nsw;apply(f_equal N.of_nat)in E;rewrite N2Nat.id in E;cbn in E;tauto.
Qed.
End Qz31f2.

Module Qz31f3.
Import Qz3052.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qzd80 Qz1ae5 Qz209d Qz209e Qz21dd Qz20e4 Qz20af Qz2448 Qz265b Qz1f71 Qz12c Qz45f Qz13e3 Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qz26 Qz30c Qz13d6 Qz2ef2 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz47f Qz7ca Qz7cd Qzeb Qz1928 Qz1d0 Qz2fff Qz3042 Qz2ea4 Qz301e Qz301f Qz307e Qz1e3 Qzd81 Qzf20 Qzf Qz1197 Qz15 Qz6f Qza01 Qz2f7d Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1a6b Qz31f2 Qz2c8e Qzf1f Qz190f Qz22cc Qz1eda.
Import Qz304b Qz3050 Qz36a.
Definition receipt_creation_bindings {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
cleanup_step(dec_clock x)y j ->suspended_creation x ->preserves_regions x y bs tx msg fence first.
End Qz31f3.

Module Qz31f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21dd Qz25a6 Qz1a70 Qz12c Qz1b30 Qz1f6e Qz36a Qz1cb5 Qz13b8 Qz1c59 Qz1c5b Qza0 Qza1 Qz2ec4 Qz2eec Qz2ec3 Qz2ec5 Qz2ec2 Qzf20 Qzf Qz1a0.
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
End Qz31f4.

Module Qz31f5.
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
Import Qz1d87 Qz2244 Qz2247 Qz227c Qz25ab Qz2241 Qz2236 Qz2235 Qz227b Qz259a Qz25a8 Qz25aa Qz2246 Qz24e0 Qz24e2 Qz2448 Qz1a70 Qz1f6b Qz24e8 Qz10bb Qz12c Qzd Qz257 Qz37d Qz45e Qz200 Qz96 Qz1b20 Qzd9f Qz26 Qz2eed Qzd6c Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qza14 Qza0 Qz2ec3 Qz1e3 Qz1a68 Qzf Qz1197 Qz1029 Qz15 Qz1a0.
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
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz1d0.entry_call x(strlit "emit_transfer_log")args body ls rt ->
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
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz1d0.entry_call x(strlit "emit_transfer_log")args body ls rt ->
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
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz1d0.entry_call x(strlit "htab_set")args body ls rt ->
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
End Qz31f5.

Module Qz31f6.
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
Import Qz1d87 Qz25a6 Qz25af Qz25b2 Qz25aa Qz2448 Qz1f6b Qzf1f Qz13eb Qz1b30 Qz200 Qz36a Qzfc5 Qz26 Qz2eed Qzd6c Qz1cb5 Qz2eee Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qz2ec3 Qz31f5 Qz1ba7 Qzf Qz1197 Qz15 Qz1a0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem destruct_packet_site input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call s ->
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
End Qz31f6.

Module Qz31f7.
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
Import list.
Import Qz505 Qz2185 Qz1db0 Qz10bb Qz1bd7 Qze14 Qz12c Qzd Qz2e89 Qz13eb Qz1727 Qz96 Qz136 Qz9c Qz2da Qz1ccc Qz1f45 Qz169f Qz483 Qz1c07 Qz1033 Qz1cc2 Qz487 Qz1974 Qz1f42 Qz1f41 Qz1f44 Qz2e94 Qz1c2f Qz1e Qz95b Qz959 Qz2ef Qz4a8 Qz95a Qz30f Qz1d0 Qza1 Qz1248 Qzf Qz1029 Qz1b2b Qza01 Qz84f Qz2e92 Qz1e2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Definition store_clear(ev p:word 64):=
forall i,List.In i [64;72;96;192] ->p<>(ev+n2w i)%w.

Definition store_scratch {F}(s:state 64 F) ev rec l (x:state 64 F):=
qbb s ev rec x /\placeP x ev rec l /\
forall p,kept_class ev rec p ->w2n rec<=w2n p ->store_clear ev p ->
cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p).

Lemma store_scratch_keep {F}(s x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
qbb s ev rec z ->
(forall p,w2n rec<=w2n p ->store_clear ev p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap (_ & (_ & Bank & Handle) & Cells) Q Keep.
pose proof(proj1(proj1 Q))as St.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Symbol:forall i,List.In i [8;88;232] ->gas_cell z ev i=gas_cell x ev i).
{ intros i K;unfold gas_cell;apply Keep.
- rewrite Off by(cbn in K;intuition lia);cbn in K;intuition lia.
- intros j J Eq;apply(f_equal (@w2n 64))in Eq.
rewrite !Off in Eq by(cbn in K,J;intuition lia);cbn in K,J;intuition lia. }
split;[exact Q|];split.
- split;[exact St|];split.
+ intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Bank base cap B C).
+ rewrite Symbol by(cbn;auto);exact Handle.
- intros p Cl Hi Clear Init.
destruct(Cells p Cl Hi Clear Init)as(_ & Away & Eq).
split;[exact St|split].
+ intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Away base cap B C).
+ exact(eq_trans(Keep p Hi Clear)Eq).
Qed.

Lemma store_scratch_high {F}(s x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
(forall k,List.In k Qz1ccc.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall p,w2n rec<=w2n p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap X Keys Words.
exact(store_scratch_keep s x z ev rec l Fr Gap X
(high_keys_banks s x z ev rec Fr Gap Keys Words (proj1(proj1 X))(proj2(proj1 X)))
(fun p H _=>Words p H)).
Qed.

Lemma store_scratch_lexical {F}(s t o:state 64 F) ev rec stmt r writers l:
checked_extra_effects refund96(create_direct writers) stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s(store_scratch o ev rec l)site f args) ->
store_scratch o ev rec l s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->store_scratch o ev rec l t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=store_scratch o ev rec l).
assert(Data:forall x y,memory_globals y=memory_globals x ->Q x ->Q y).
{ intros x y Eq (B & Pl & Cells).
split;[exact(qbb_data o x y ev rec Eq B)|split;[exact(placeP_data x y ev rec l Eq Pl)|]].
intros p Cl Hi Clear Init;exact(cellP_data x y ev rec p _ Eq (Cells p Cl Hi Clear Init)). }
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Data x y E)).

assert(Calls:forall site f args,writes_or_reads(create_direct writers)f=true ->calls_here site f args ->preserves_lexical_invocation stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold create_direct in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(stack_inv_q stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
destruct Ptr as(Pl & Cells).
split;[exact(placement_stack_writer stmt s ev rec l M Fr Gap site f args Se Here x b ls rt r0 z At Pl En Body Fl)|].
intros p Cl Hi Clear Init.
exact(packet_stack_writer stmt s ev rec p _ M Fr Gap Cl site f args Se Here x b ls rt r0 z At (Cells p Cl Hi Clear Init) En Body Fl).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
refine(store_scratch_keep o x z ev rec l Fr Gap (conj Ix Ptr) (charge_inv_q stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl) _).
intros addr _ Clear.
assert(Away:forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1cc2.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)Ev
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
refine(store_scratch_keep o x z ev rec l Fr Gap (conj Ix Ptr) (credit_inv_light stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl) _).
intros addr _ Clear.
assert(Away:forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1cc2.credit_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ [strlit "min"] r0(proj1 Mx)Ev
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }

refine(lexical_phrase_check stmt s Q Data (fun p=>refund96 p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
refine(store_scratch_keep o x z ev rec l Fr Gap Ix
(proj1(refund96_keep x z o ev rec _ _ r0 (ev+n2w 112)%w (or_introl eq_refl) Sp Fr Gap (proj1 Ix) Body Fl)) _).
intros addr _ Clear.
pose proof(proj1(proj1(proj1(proj1(proj1 Ix)))))as Ev.
lazymatch type of Body with evaluate(panLang.Store ?a ?e,x)=_ =>
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Fl;contradiction)
end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sp Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body))).
apply Clear;cbn in In|-*;tauto.
Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Theorem store_scratch_body {F}(s h t:state 64 F) ev rec kb bs lower r l:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
store_scratch s ev rec l h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->store_scratch s ev rec l t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(store_scratch_lexical h t s ev rec _ r store_writers l store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold store_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(store_scratch_high s x z ev rec l Fr Gap (conj W Ptr) _ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
refine(store_scratch_high s x z ev rec l Fr Gap (conj W Ptr) _ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f storage_table_writers)by(unfold storage_table_writers;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G & Words).
exact(store_scratch_high s x z ev rec l Fr Gap (conj W Ptr) G Words).
Qed.
End Qz31f7.

Module Qz31f8.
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
Import Qz21dd Qz2257 Qz2b49 Qz1c10 Qzd Qz2e78 Qz2e79 Qz13e7 Qz13eb Qz1b30 Qz200 Qz96 Qz136 Qz1b20 Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qz483 Qz1c07 Qz1f44 Qz2e94 Qzf33 Qz1e Qz95b Qz13b8 Qz1b17 Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz2e9e Qz2eba Qz305e Qz2e9c Qz2e9d Qz31f7 Qz2e91 Qz1ba7 Qz1b21 Qz1e3 Qzf Qz819 Qz15 Qza01 Qz84f Qz2e9a.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem packet_sstore input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock t ->store_memory lower s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
store_table_duties start lower s ev rec msg ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall watch,contained_word base len watch ->packet_store_sites s lower ev rec msg watch) ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Memory Nest Buf C Move Tables Extra.
pose proof X as(St & (Act & _) & Place).
pose proof(store_sites_warm input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart) in Lim.
assert(Handler:forall h y r,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->
finish_or_error r ->store_scratch s ev rec l y).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).
refine(store_scratch_body s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia) ltac:(lia) All (Frames h At E) _ Body Flow ltac:(lia)).
split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l (f_equal (@memory_globals _) E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _ (f_equal (@memory_globals _) E) Cell). }
destruct(store_dispatch_handler s t ev rec Fetch Ms Fr Gap St Buf
(fun h At E _ _ y r Body Flow=>proj1(Handler h y r At E Body Flow)) Run)as((_ & Obs) & _).
pose proof(routed_place_dispatch s t ev rec l 85 _ _ sstore_route sstore_fn Fetch Ms Fr Gap
(fun h y r At E Body Flow=>proj1(proj2(Handler h y r At E Body Flow))) Run)as Post.
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
assert(Safe:store_clear ev addr).
{ intros i I Eq;apply(f_equal (@w2n 64))in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
rewrite Off in Eq by(cbn in I;intuition lia).
destruct(active_cell_shape_hp s ev rec hp addr(full_pair s ev rec Act)Fr Hp A)as[Low|[Mid|[->| ->]]];
rewrite ?Off in Eq by lia;cbn in I;intuition lia. }
refine(routed_target_cell frame_dispatch_call s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h y r At E Body Flow;exact(proj2(proj2(Handler h y r At E Body Flow))addr Clear Above Safe Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall addr,contained_word base len addr ->memory t addr=memory s addr).
{ intros p r Member base len Seg addr Cell.
refine(store_dispatch_packets input ctxt s0 k s t ev rec tail lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Site Fetch Run Time St Buf Fr Gap L C Memory p r Member base len Seg addr Cell _).
refine(packet_calls_from_layout input ctxt s0 k lower s ev rec msg addr D Site U P _
(packet_duties_from_reads start s lower ev rec msg addr Tables (Extra p r Member base len Seg addr Cell))).
rewrite Run;exact Time. }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qz31f8.

Module Qz31f9.
Import Qz1a9c Qz1d89 Qz18d2 Qz2e86 Qza12.
Import Qz1f41 Qz2ebd Qzd Qz30f Qz1029.
Import Qz2e9f.
Import Qz31f4 Qz31f6 Qz2ec3 Qz20d3 Qz209c Qz2ec8 Qz2f3e Qz1c59 Qz1ae5 Qz2efa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qz2448 Qz1a70 Qz200 Qz207 Qz36a Qzd9f Qzfc5 Qz26 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz2ef Qz7ca Qz1d0 Qza0 Qz2eab Qz2ea4 Qz2ea5 Qz2eae Qz3020 Qz2ecf Qz30e1 Qz31f8 Qz2e9e Qz304b Qz2ed2 Qz305f Qz3050 Qz3052 Qz305b Qz2ee2 Qz1ba7 Qz1b21 Qzf20 Qzf Qz819 Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_store_at_edges input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->payment_light_sites start lower ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->forall a,state_frame a=state_frame x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
target_edges start head lower bs tx msg fence first (payment_history Live head) pl rows n bo arr log builder ->
let Aux:=fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x in
packet_store_step start head lower bs tx msg fence first Live Aux.
Proof.
intros D start U P At Sites RootAt Heap Edges Aux x y j Past On Run Next Lx H Ly Cut W Bank Full Floor Own Res Logs
(Keys & Targets) pc u b a Pc Site Fetch Other Body End Here Bound NC EndFull No Writer Move Copy root stack ev rec tail l Nest Chain X Buf Order.
pose proof(history_next Live head x y H Past On Run Lx (fun _=>Ly))as Hy.
assert(Test:target_writer a b).
{ split;[split;[exact No|unfold payment_read_byte;tauto]|exact Writer]. }
pose proof(Edges x y j Past On Run Next (conj Lx H)(conj Ly Hy) Cut W Bank Keys Targets
pc u b (conj NC(conj Pc EndFull)) Here Fetch Test Body ev rec tail Chain)as StoreCalls.
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[I _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Entry.
assert(TimeX:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia).
destruct(RootAt x Past On TimeX Lx a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x Lx)as(owns & RuntimeAtX & RootQuery).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(receipt_origin_readable head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(target_from_stack head bs msg x ev rec tail Targets Chain Missing). }
pose proof ActWarm as(e & r & aa & ak & _ & _ & _ & L).
pose proof L as((E & R & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof(proj1(proj1 X))as(_ & R0 & _).
rewrite R0 in R;injection R as <-.
assert(Eq:state_frame a=state_frame x)by reflexivity.
assert(C:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(region & Rt & All).
exists region;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq region Rt)|].
intros p rr I base len Item;apply(All p rr I base len).
change(relocated_segment (state_frame x)p base len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf).

split.
2:{ intro Byte.
pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch Byte ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Entry)
as(_ & Links & W1 & W2).
pose proof Tables as(hp & _ & _ & _ & Ptr & _).
assert(Ca:current_chain a ev rec tail).
{ destruct Chain as(Ev & Cur & Ch);exact(conj Ev(conj Cur(spill_chain_memory x a ev rec _ eq_refl Ch))). }
destruct(destruct_packet_site input ctxt s0 k a u ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fa Body Bound CallLayout Links (readable_target_frame bs tx msg fence first x a ev eq_refl Target)
Jname Fields255 LeftJ RightJ Ca Nest X Ptr Ba C
(reserved_log_transfer x a bs tx msg fence first ev Eq (Logs ev rec tail Chain ev rec (or_introl eq_refl)))
(receipt_order_frame x a Eq Order))as(Headers & J).
refine(destruct_packet_return start x a u y root stack ev rec tail l bs tx msg fence first hp Eq End _
Chain Nest Full Floor Own Order X Ptr Move Headers J).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia. }
intro WriteOp.
destruct(StoreCalls WriteOp)as(Source & Protect).
pose proof(Protect C)as Clear.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(dispatch_store_duties input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
FloorR LeftJ RightJ
(store_driver_from_source input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive CallerLinks
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
Jname ltac:(rewrite Body;exact Bound) Source))as Duties.

refine(packet_sstore input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fa Body X Fr Gap (proj2 L) U P Bound Cells Nest Ba C Move
(handler_table_duties input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site) (ordinary_store_duties start lower a ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail)) Duties))
_).
intros p r I base len Rel watch Cell.
refine(store_sites_with_original a lower ev rec msg watch
(packet_at_original input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first ((ev,rec)::tail)
D Site ActWarm (proj1 Source) C Clear p r I base len Rel watch Cell)
_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH) site args x' body ls rt v z Lex Call Q En Run' Time') watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard C p r I base len Rel)as Away.
destruct C as(owns0 & RT & Above).
destruct(Above p r I base len Rel)as(Own0 & High).
exists (watched_region base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(runtime_table_restriction a bs tx msg fence first owns0 _ _ RT).
intros b0 n0 (-> & ->);exact Own0.
- refine(conj (conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(rows_frame_step x' (set_locals ls(dec_clock x')) bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
LeftJ RightJ eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(readable_target_frame bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(dispatch_store_seed input ctxt s0 k a h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH (proj1(proj1 Entry)) ActWarm IxLive Ta (proj1 Source))
as(_ & kb & cm & target & _ & _ & Kb & _ & _ & PtrH & CellH & _).
exact(proj2(store_row_calls_from_reads input ctxt s0 k lower a ev bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive CallerLinks Ta U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site) Jname Source
h AtH EqH kb cm target Kb PtrH CellH site (strlit "get_storage") args x' body ls rt v z
(or_intror(or_intror eq_refl)) Lex Call En Run' Time') eq_refl watch).
Qed.
End Qz31f9.

Module Qz31fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae5 Qz1f0e Qz1a70 Qz200 Qz207 Qz36a Qzd9f Qzfc5 Qzf58 Qz70 Qz7ca Qz1d0 Qza0 Qz2e75 Qz2ee5 Qz2ebc Qz30e1 Qz2ebb Qz1ba7 Qz1b21 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_load_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a) ->
load_packet_site start head lower bs pl rows n bo arr tx log builder msg fence first Live ->
packet_stationary_step start head lower bs tx msg fence first Live (fun v=>v=84).
Proof.
intros D start U P Tables LoadAt x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(e & r & aa & ak & Fr & _ & Gap & L).
pose proof L as((E & R & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.

pose proof(proj1(proj1 X))as(_ & R0 & _).
rewrite R0 in R;injection R as <-.
unfold w2w in Fetch;change(w2n op=84)in Byte;rewrite Byte in Fetch.
assert(C:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf).

destruct(LoadAt x Prefix On TimeX LiveX a u Eq Site Fetch Run Time ev rec tail Chain C)as(Owner & Apart).
destruct(receipt_load_from_owner input ctxt s0 k a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D Site (proj2 L) Owner)as(Head & Recipient).
refine(packet_sload input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap (proj2 L) U P Time Head Nest Ba C Move _).
refine(dispatch_packet_reads input ctxt s0 k lower a ev rec tail bs pl rows n bo arr tx log builder msg fence first aa ak
D Site U P _ (proj1 X) Fr (proj2 L) _ Recipient C Apart).
- rewrite Run;exact Time.
- intros kb K.
destruct(receipt_cache_at_dispatch input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site Owner K)
as(_ & ws & item & _ & Work & _ & _ & _ & Pre & Sep).
exists ws,item;exact(conj Work(conj Sep(cache_frame_eq a (state_frame a) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre))).
Qed.
End Qz31fa.

Module Qz31fb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c00 Qzeec Qz505 Qz1d9b Qz1db0 Qz20f3 Qz1db3 Qz1db2 Qz1bff Qz1bbb Qzd Qz1418 Qz13eb Qz13e3 Qz170d Qz171b Qz170c Qz1716 Qz200 Qz96 Qz136 Qz1ccc Qzd6c Qz483 Qz1414 Qz1033 Qz1e Qze13 Qz1bf6 Qzfa Qz1248 Qzd81 Qzf Qz1029 Qza01 Qz1915 Qz84f Qz9b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

(* TSTORE framing does not use a length or a gas bound. *)
Lemma high_bank_only {F}(h x z:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
bank_words h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
bank_words h z ev rec.
Proof.
intros Fr Gap (Live & Obs) Keys Words.
pose proof(executing_stack_floor x ev rec Live)as Lo.
split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys (fun a A=>Words a (N.le_trans _ _ _ Lo A)) Live)|].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(executing_stack_floor x ev rec Live)as Floor.
destruct A as[[(off & Small & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Theorem tstore_banked_only {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
executing_stack_state h ev rec ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
bank_words h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(checked_lexical_exit (function_body guestFn_op_tstore) h (fun x=>bank_words h x ev rec)
(fun x y H _ _ W=>bank_words_data h x y ev rec H W) tstore_allowed _ M tstore_checked r t
(conj Live(fun _ _=>eq_refl)) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Bank En Body Flow.
exact(banked_stack_invocation _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(bank_words_data h x z ev rec D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(high_bank_only h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(high_bank_only h x z ev rec Fr Gap W).
+ exact(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.

Theorem tstore_dispatch_banked_only {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP guest_table(strlit "op_tstore")=Some([],(function_body guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 93)))).
pose proof(rt_same s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w 93))=(r,z) ->finish_or_error r ->
bank_words s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 93)) z _ _ _
(fun x=>bank_words s x ev rec) r tstore_route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq B;exact(bank_words_data s x y ev rec Eq B).
- intros y o Body Flow.
exact(tstore_banked_only h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o
Ms Ready (proj1(proj1 Live)) Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap Action Run).
Qed.
End Qz31fb.

Module Qz31fc.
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
Import Qz21dd Qz2257 Qz2b49 Qz2b48 Qz2e78 Qz13e7 Qz13eb Qz13e3 Qz1b30 Qz171b Qz170c Qz1716 Qz200 Qz136 Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz1c07 Qz1e Qz13b8 Qzfa Qz1b17 Qz2ef Qz1d0 Qzf2c Qza1 Qz2e91 Qz31fb Qz1ba7 Qz1b21 Qzd81 Qzf Qz819 Qz15 Qz9b.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

(* TSTORE can mutate the transaction tables. It suffices to frame the
   actual relocated arrays, including those of suspended frames. *)
Theorem packet_tstore input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move Heap.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & Hp & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
destruct(tstore_dispatch_placement s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap (conj(conj St Place)Buf) R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(Post & _).
destruct(tstore_dispatch_banked_only s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap St R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(_ & Obs).
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
refine(simple_target_cell _ start s t ev rec 93 _ ltac:(cbn;tauto) Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Hst:executing_stack_state h ev rec)by exact(executing_stack_data s h ev rec (f_equal (@memory_globals _) E) St).
rewrite <-(f_equal (@memory _ _) E:memory h=memory s).
refine(transient_target_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit) Ready (proj1(proj1 Hst)) Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia) Clear _ _);try now rewrite G.
- rewrite(f_equal (@memory _ _) E:memory h=memory s);exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _) E) Live).
- now left. }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qz31fc.

Module Qz31fd.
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
Import Qzd80 Qze0e Qz2e9 Qz505 Qz2c1 Qz1a70 Qz1db1 Qz1cdb Qz1038 Qzd Qz1c13 Qz16f2 Qz1d8e Qz1b8 Qz170d Qz1709 Qz170b Qz1727 Qz170c Qz136 Qz1700 Qz169f Qzd6c Qz483 Qz1e Qze13 Qz959 Qzb0 Qz17aa Qz95a Qz165e Qz1257 Qz30f Qz1d0 Qza0 Qz2e80 Qzd81 Qzf20 Qzf Qz819 Qz13c1 Qz1029 Qza01 Qz84f Qz848 Qz1a0 Qzc7 Qz12ce Qz9b.
Import Qz1701.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qz1257.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qz1257.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qz1257.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:
state_frame y=state_frame x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq (owns & b & n & R & Rest).
exists owns,b,n;exact(conj(preserve_reservations_frame x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem owner_jcall_packet {F}(u t:state 64 F) g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
Qz1d0.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->) Before After Hg En Run Item.
destruct(jrow_entry u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(rt_same u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1709.jset_lookup)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V (reached_root _ s) Run (packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1709.jdel_lookup)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K (reached_root _ s) Run (packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
Qz1d0.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(set_transient_jcall e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:evm_quiet_fn g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return u t g args b ls rt r (proj1(proj1 Owner)) Quiet Enter Run Flow)
as(ret & ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach transient_body e (panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma transient_packet_tail {F}(e:state 64 F) bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz1d0.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L (conj eq_refl eq_refl) Kind En Body Logic.I Item).
Qed.

Theorem transient_packet_word {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
destruct Item as(owns & base & len & Rt & O & High & Cell).
pose proof Rt as(hh & _ & _ & _ & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(E:hh=h)by(unfold heap_ptr_at in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n(block_key_address bs)+52<=w2n a /\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold contained_word in Cell;destruct High as[H|[H _]];destruct Order;lia. }
assert(Past:w2n(block_key_address bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz169f.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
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
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & Be2 & _).
pose proof(combine_runtime_regions e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k).
assert(R2:runtime_tables_owning x2 bs tx msg fence first wide).
{ refine(owning_storage_key_frame e x2 bs tx msg fence first wide Both _ (proj1 Order)(proj2 Order) _ _ _ _).
- right;left;apply Qze0e.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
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
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest Item5)(Keep a (proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz1d0.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run (packet_word_frame y (set_locals ls(dec_clock y)) bs tx log msg fence first addr eq_refl Item)).
Qed.
End Qz31fd.

Module Qz31fe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd80 Qz1cef Qzd Qz1708 Qz170c Qz96 Qz136 Qz956 Qz1e Qz169d Qz30f Qz1d0 Qz2e80 Qz169b Qzf Qz1029 Qz1a0.
Import Qz1701.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem tstore_packet_entry {F}(h y:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz1d0.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->
journal_word y bs tx log msg fence first addr.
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
End Qz31fe.

Module Qz31ff.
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
Import Qzeec Qz505 Qz21dd Qz1d9b Qz1f2d Qz1db0 Qz1db3 Qz1db2 Qzd Qz2e78 Qz362 Qz13e7 Qz13eb Qz13e3 Qz1b30 Qz171b Qz170c Qz1716 Qz200 Qz136 Qz1ccc Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz483 Qz1c07 Qz1033 Qz1e Qze13 Qz13b8 Qz1bf6 Qzfa Qz1b17 Qz2ef Qz1d0 Qzf2c Qza1 Qz2e80 Qz31fc Qz2e8e Qz2e91 Qz31fd Qz31fe Qz1248 Qz1ba7 Qzd81 Qzf Qz819 Qz1029 Qz15 Qz1b2b Qza01 Qz84f Qz9b.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem transient_packet_body {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=w2n rec ->executing_stack_state h ev rec ->
evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
w2n kb+32<=w2n bs ->
kept_class ev rec addr ->cellP h ev rec addr(memory h addr) ->
journal_word h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Bounds:w2n bs<=w2n addr /\w2n addr+8<=scratchStart).
{ destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;destruct High as[H|[H _]];destruct Order;lia. }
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
(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem transient_packet_observe input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(Cells:kept_class ev rec addr /\handler_outside ev rec addr /\cellP s ev rec addr(memory s addr)).
{ apply below_slot;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold contained_word in Cell;lia. }
destruct Cells as(Clear & Hand & Live).
refine(simple_target_cell _ start s t ev rec 93 _ ltac:(cbn;tauto) Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Hst:executing_stack_state h ev rec)by exact(executing_stack_data s h ev rec (f_equal (@memory_globals _) E) St).
rewrite <-(f_equal (@memory _ _) E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit) Ready (proj1(proj1 Hst)) Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia) Clear _ _);try now rewrite G.
- rewrite(f_equal (@memory _ _) E:memory h=memory s);exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _) E) Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
Theorem packet_tstore_ready input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move.
refine(packet_tstore input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move _).
intros p r I b len Dseg addr Cell.
destruct C as(owns & Rt & All).
destruct(All p r I b len Dseg)as(O & Floor).
refine(transient_packet_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first addr
D Site Fetch Run (proj1 X) Fr Gap R Before After J Cap _).
exists owns,b,len;exact(conj Rt(conj O(conj (or_introl Floor) Cell))).
Qed.
End Qz31ff.
