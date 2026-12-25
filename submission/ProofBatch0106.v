From Candidate Require Import ProofBatch0066 ProofBatch0062 ProofBatch0055 ProofBatch0046 ProofBatch0048 ProofBatch0053 ProofBatch0044 ProofBatch0039 ProofBatch0054 ProofBatch0014 ProofBatch0001 ProofBatch0004 ProofBatch0007 ProofBatch0021 ProofBatch0000 ProofBatch0002 ProofBatch0038 ProofBatch0034 ProofBatch0072 ProofBatch0073 ProofBatch0105 ProofBatch0102 ProofBatch0036 ProofBatch0006 ProofBatch0030 ProofBatch0063 ProofBatch0057 ProofBatch0027 ProofBatch0011 ProofBatch0040 ProofBatch0010 ProofBatch0012 ProofBatch0043 ProofBatch0031 ProofBatch0051 ProofBatch0081 ProofBatch0059 ProofBatch0042 ProofBatch0045 ProofBatch0049 ProofBatch0029 ProofBatch0024 ProofBatch0028 ProofBatch0025 ProofBatch0022 ProofBatch0003 ProofBatch0050 ProofBatch0052 ProofBatch0023 ProofBatch0060 ProofBatch0067 ProofBatch0061 ProofBatch0037 ProofBatch0078 ProofBatch0069 ProofBatch0104 ProofBatch0075 ProofBatch0074 ProofBatch0088 ProofBatch0089 ProofBatch0092 ProofBatch0071 ProofBatch0056 ProofBatch0093 ProofBatch0070 ProofBatch0065 ProofBatch0087 ProofBatch0103 ProofBatch0095 ProofBatch0094 ProofBatch0013 ProofBatch0083 ProofBatch0101 ProofBatch0080 ProofBatch0084 ProofBatch0096 ProofBatch0076 ProofBatch0085 ProofBatch0100 ProofBatch0064 ProofBatch0035 ProofBatch0091 ProofBatch0099 ProofBatch0098 ProofBatch0032 ProofBatch0082 ProofBatch0097 ProofBatch0058 ProofBatch0041 ProofBatch0068.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.

Module Qz2780.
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
Import Qz13bd Qz13a0 Qz118e Qze1e Qze2a Qz9a6 Qze0b Qzaa3 Qzd65 Qzd62 Qz8b7 Qzd66 Qz662 Qz8f2 Qz621 Qzdf7 Qz1c3 Qz23 Qz8b8 Qz81 Qze1 Qz2ac Qz5 Qz3 Qz1 Qz18 Qz1e Qze3 Qz54 Qz5d5 Qz1c6 Qz44f.
Import Qz13c7 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772 Qz277a.
Import words.
Import Qz13c6 Qz13c7 Qz13c8 Qz13be Qze09 Qze23 Qze10 Qze1e Qze0b Qz4e8 Qz3d2 Qz621 Qze01 Qzd65 Qzd66 Qzd62 Qz8b7 Qzdf7 Qz8f2 Qz1c3 Qz23 Qz450 Qzd4 Qz44f Qz5d5 Qz1c6 Qz8b8 Qz54 Qz2ac Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qze3 Qz1.
Import Qz13c9 Qz1685 Qz168c Qz168d Qz1690 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772 Qz277c.
Import Qz277e Qz670 Qzde Qz1266 Qz4a Qz277f Qz13a0 Qz4f Qz118e Qz1691 Qzd5e Qzd5d Qze51 Qze27 Qze25.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
(* P5 (A): the normal system dispatch (delegation guard, copy, warming, delegated code, final stores) keeps the transaction record. *)
Lemma tx_below_msg {F}(s:state 64 F)bs tx msg fence first owns a off:
message_tables_owning s bs tx msg fence first owns ->contained_word tx 72 a ->off<=176 ->
w2n a<scratchStart /\a<>(msg+n2w off)%w.
Proof.
intros(hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _)(In1 & In2)Off.
pose proof limit_scratch;pose proof(w2n_lt(heap_limit:word 64)).
split;[lia|intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia].
Qed.
Lemma pair_to_base_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp & segs & recs & zns & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segs,recs,zns;exact(conj Dir(conj Snap(conj(proj1 Ix)(conj Floor(conj Bound(conj Regions(proj1 Reads))))))).
Qed.
End Qz2780.

Module Qz2781.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz13cc Qzf3f Qzf40 Qzf3e Qzf41 Qze45 Qz36d Qz8b1 Qz5d5 Qzde Qz2b5 ProtectedGlobal Qz17c Qz64e Qz1 Qz1c6 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1765 Qz6f5 Qz4a Qzd66 Qz13ce Qze06 Qzdc9 Qze24 Qze23 Qzaa3 Qze01 Qz13be Qzd4 Qz159 Qz670.
Lemma warm_frame_slots {F}(s t:state 64 F)msg:
(forall i: N,152<=i<=160 ->gas_cell t msg i=gas_cell s msg i) ->
message_warm_order s msg ->message_warm_order t msg.
Proof.
intros Keep Order.
change(w2n msg+176<=w2n(theWord(gas_cell t msg 152)) /\w2n(theWord(gas_cell t msg 152))+88<=w2n(theWord(gas_cell t msg 160))).
rewrite !Keep by lia;exact Order.
Qed.

Lemma exceptional_warm_order {F}(s t:state 64 F)rv bs tx msg fence first owns:
mapped s ->has_word s(strlit "msg")msg ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome true rv,t) ->
message_warm_order s msg ->message_warm_order t msg.
Proof.
intros M Msg Group Run Order.
destruct(exceptional_delegation_guard _ s s t msg rv (proj1 M)(reached_root code_resume_tail s)Msg Run)
as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:message_tables_owning gate bs tx msg fence first owns).
{ change(message_tables_owning(state_frame gate)bs tx msg fence first owns);now rewrite Frame. }
destruct(finished_delegated_buffer gate ended true rv bs tx msg fence first owns Mg Gate Eval)
as[(Bad & _)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1 Mc) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Gate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
change(message_warm_order(state_frame t)msg);rewrite Exit,End.
refine(warm_frame_slots gate last msg _ _).
- intros i R;unfold gas_cell;rewrite Memory;apply Keep;left.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- change(message_warm_order(state_frame gate)msg);now rewrite Frame.
Qed.

Lemma handler_warm_order {F}(start h t:state 64 F) lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
message_tables_owning h bs tx msg fence first owns ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
message_warm_order h msg ->message_warm_order t msg.
Proof.
intros M Base U P At Time Fr Ev Msg Snap Group Run.
destruct(matched_handler_footprint start h t lower child msg rv [] eq_refl M Base U P At Time Fr Ev Msg Snap Run)as(_ & Words).
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
change(w2n hp<=scratchStart)in Hi.
apply warm_frame_slots;intros i R;unfold gas_cell;apply Words.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2781.

Module Qz2782.
Import Qz2781 Qz1765.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11e5 Qz1191 Qz118b Qzd64 Qz8b7 Qzdfe Qze18 Qz621 Qze01 Qzdc8 Qze05 Qz8cc Qzde Qz184 Qz3d2 Qz1c3 Qz44f Qz8f2 Qzd4 Qz54 Qz1c6 Qz5d5 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qzd65 Qze31 Qz13bd Qz13a0 Qze40 Qz118e Qz4a Qze77 Qze11 Qzd0e Qz870 Qz3e4 Qz17c Qzd66 Qzdf7 Qzd5e Qz1c7 Qzd6f Qz662 Qz670 Qzd60.
Open Scope N_scope.
Import Qz16a4 Qz16aa Qz1695 Qz670.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz13be Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772 Qz277a.

(* Pair (account + storage index) version of SystemDispatchRecipientCatalog. *)

(* P5 head seed: the system recipient dispatch keeps the tx record and journal-target headers. *)
Theorem system_dispatch_recipient_owned_txh input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot post msg 152 first /\message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
(message_warm_order s msg ->message_warm_order post msg) /\
(forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before_pair ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame_pair s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before_pair input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame_pair ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(TxRecip:forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(message_group_block_rows ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as TablesEnt.
pose proof(withdrawal_catalog_before_forget_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)as ScanEnt.
destruct(ext_code_keeps_txh input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Visit))TablesEnt ScanEnt
Base Front Lo ltac:(lia) Addr U P Call Cut)as(_ & TxK).
intros a In;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':contained_word tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(state_frame ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:message_warm_order s msg ->message_warm_order post msg).
{ apply warm_frame_slots;intros i RangeI;unfold gas_cell;apply Observed;left.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz2782.

Module Qz2783.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze22 Qz13c2 Qz13c4 Qz118e Qz1194 Qzd65 Qzd66 Qze40 Qz8b7 Qzde Qz184 Qze0b Qzaa3 Qz118b Qz159 Qz662 Qz670 Qzd4 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz1 Qz54 Qze3 Qz2ac.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz13c5 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772.

(* Pair (account + storage index) version of FinishedWarmingCatalog. *)

Import Parameters.
Import Qz277f Qz1695 Qz1697 Qz16aa Qz13c3 Qzc0c Qz8c5 Qzd65 Qzd60 Qzc08 Qz6a5 Qz6aa.
Import Qz670 Qzde Qz1266 Qz4a Qz2773 Qz277b Qz1b77 Qze1f Qze0c.
(* P5 head seed: the delegation warming keeps the tx record and the journal-target headers. *)
Theorem finished_warming_catalog_txh {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_before_pair copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_before_pair warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(active_catalog_older_frame_before_pair copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before & Kept).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(returning_delegation_fee_catalog_before_pair s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_ & _ & Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(tx_below_child s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|
exact(tx_below_child s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before & Kept).
split;[exact(proj2(warm_message_retains_fenced_catalog_pair s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory (w2n fence) Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write))|].
destruct(warm_message_table s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_ & _ & Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j & tb & Ij & Gj & Ca).
destruct(warm_message_retains_peers s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)
as(hq & oq & fq & wq & Hq & Blq & Trq & Wmq & Grq & NDq & Peer).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fq r Trq Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(row_binding_member s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))
as(xs' & w0 & ys' & Eq' & ((_ & Gw) & _)).
change(gas_cell s msg 152=Word(table_address w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(table_address q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(nodup_app_disjoint _ _ (table_address q) NDq).
+ rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+ rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
End Qz2783.

Module Qz2784.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz13be Qz118b Qzd64 Qz8b7 Qz1194 Qz118e Qz184 Qz4a Qze11 Qzde Qz3d2 Qz107e Qzdc9 Qze06 Qze0b Qze2a Qze23 Qze10 Qzd62 Qze01 Qze1e Qzaa3 Qz9d Qz54 Qze3 Qz81 Qze1 Qz18 Qz1e Qz5 Qz3 Qz13c5 Qzd66 Qz662 Qzd65 Qzd4 Qz159 Qz4f Qz7ca Qz1c7 Qz1 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz13c6 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772.

(* Pair (account + storage index) version of DispatchCatalogDelegationCopy. *)

Import Qz277c Qz277f Qz2783 Qz1695 Qz16aa Qz670.
(* P5 head seed: the delegation copy relation with tx-record and journal-header keeps at gate, copied and warmed. *)
Definition dispatch_copy_txh {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\(forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\state_frame t=state_frame ended /\
has_word gate(strlit "msg")msg /\leaf_table_slot gate msg 152 first /\
message_tables_owning gate bs tx msg fence first owns /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\
((raised=false /\delegation_exit gate ended gate false rv /\
active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached delegation_guard_tail gate dispatch_copy_rest copied /\(forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) /\
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot copied msg 152 first /\message_warm_handle copied child msg /\delegation_exit gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\
state_frame last=state_frame fin /\has_word warmed(strlit "daddr")key /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_before_pair warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).

Theorem dispatch_through_delegation_copy_txh {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->frame_record child ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome raised rv,t) ->
dispatch_copy_txh s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold dispatch_copy_txh.
change(evaluate(code_resume_tail,s)=(preparation_outcome raised rv,t))in Run.
assert(Guard:exists gate ended,reached code_resume_tail s delegation_guard_tail gate /\
has_word gate(strlit "msg")msg /\state_frame gate=state_frame s /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\state_frame t=state_frame ended).
{ destruct raised;[eapply exceptional_delegation_guard|eapply returning_delegation_guard];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(active_block_transaction_tables(state_frame gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(withdrawal_catalog_before_same_frame_pair s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a)
by(intros a _;change(memory(state_frame gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(finished_delegated_buffer gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(Qz7ca.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_before_pair gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TF0 & FM0 & MF0 & FH0 & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-;destruct In;lia.
- destruct(header_above_block gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1 & H1 & _ & Hi1).
unfold heap_ptr_at in H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:leaf_table_slot copied child 168 first).
{ split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact WarmCell]. }
refine(finished_warming_catalog_txh copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia) _ Tail).
exact(allocated_message_query hp stop owns Al Room).
Qed.
End Qz2784.

Module Qz2785.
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
Import Qzd70.
Import Qzd65 Qzd62.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Import Qzdf2 Qz670 Qzd66 Qzc0c Qzd5f Qzc08 Qz8c5.
(* P5 head seed: owned message record sets keep the headers of the other transaction-row tables. *)
Theorem owned_message_record_set_peer {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall row' tab' x,List.In row' tx_rows ->gas_cell s tx(record_offset row')=Word tab' ->tab'<>tab ->contained_word tab' 88 x ->memory t x=memory s x).
Proof.
intros BsR TxR MsgR (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall row' tab' x,List.In row' tx_rows ->gas_cell s tx(record_offset row')=Word tab' ->tab'<>tab ->contained_word tab' 88 x ->memory t x=memory s x).
{ intros row' tab' x InR G' Ne Cx.
destruct(row_binding_member s tx tx_rows fresh row' Tx InR)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset row')=Word(table_address q))in Gq;rewrite G' in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite ListEq in Iq.
assert(Iq':List.In q(pre++post)).
{ apply in_app_or in Iq as[A|[B|B]];[apply in_or_app;left;exact A| |apply in_or_app;right;exact B].
exfalso;subst q;apply Ne;rewrite Tq;exact(eq_sym Addr). }
apply(Keep(table_address q)88 x);[right;exists q;split;[exact Iq'|left;split;reflexivity]|now rewrite<-Tq]. }
split;[|exact(conj W Peer)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists (old++fresh)warm _ Same)as(both & warm' & NewList & BothSame & WarmSame).
destruct(split_bound_lists old fresh _ BothSame)as(old' & fresh' & MidList & OldSame & TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(same_field_bindings t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r [<-|[<-|[]]];vm_compute;discriminate.
* rewrite <-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qz2785.

Module Qz2786.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz118f Qzd64 Qz118b Qz118e Qzd65 Qzd66 Qzdf2 Qze40 Qzc08 Qzd5b Qz10e4 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6aa Qz6a5 Qz8b7 Qz8f2 Qzd4 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz139f Qz2785 Qz1695 Qz1694 Qzdf2 Qz670 Qzd64 Qzc0c Qz8c5 Qz6aa.
(* P5 head seed: owned record sets on a block row or on ts+8/ts+40 keep the journal-target headers. *)
Lemma block_row_tx_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder row j a b:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row(block_rows++[account_index_table]) ->
List.In j[16;32;48;64;24;56] ->gas_cell s bs(record_offset row)=Word a ->gas_cell s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Unique & _)Ir Ij Ga Gb Eq;subst b.
destruct(row_binding_member s bs _ old row Bl Ir)as(xs & q & ys & Eq1 & ((_ & Gq) & _)).
destruct(journal_row j Ij)as(r & Itx & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Itx)as(xs' & q' & ys' & Eq2 & ((_ & Gq') & _)).
change(gas_cell s bs(record_offset row)=Word(table_address q))in Gq.
change(gas_cell s tx(record_offset r)=Word(table_address q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(nodup_app_disjoint _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem owned_catalog_message_record_set_headers {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
(block=false ->List.In(record_offset row)[8;40]) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Mark Run.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,heap_ptr_at s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Ready:instance_group s hp owns(old++fresh))
by(eapply same_table_members;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h regular(os++fs) ->
forall item,List.In item(os++fs) ->apart_from owns item).
{ intros h os fs P Bl Tr All item I.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:message_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a)).
{ destruct block.
- destruct(owned_message_record_set_peer s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1 & W1 & P1).
split;[exact T1|split;[exact W1|]].
intros a(j & tb & Ij & Gj & Ca);destruct(journal_row j Ij)as(r' & Ir & Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(block_row_tx_apart s bs pl rows n bo arr tx log builder row j _ _ Active Member Ij Slot Gj eq_refl).
- destruct(owned_message_record_set_peer s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1 & W1 & P1).
split;[exact T1|split;[exact W1|]].
intros a(j & tb & Ij & Gj & Ca);destruct(journal_row j Ij)as(r' & Ir & Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(tx_slot_tables_apart s bs pl rows n bo arr tx log builder(record_offset row)j _ _ Active(Mark eq_refl)Ij Slot Gj eq_refl). }
destruct(Updated)as(Tables & Words & Hd).
split;[exact Tables|].
refine(conj _(conj Words Hd)).
exact(proj1(withdrawal_catalog_owned_record_set_before s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run)).
Qed.
End Qz2786.

Module Qz2787.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13a0.
Import Qz1413 Qz2786 Qz1695.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.

Local Abbreviation CBefore := (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
(* P5 head seed: the owned read marks keep the journal-target headers. *)
Theorem owned_catalog_mark_transaction_headers ceiling(s t:state 64 F) addr:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->CBefore ceiling t /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_headers ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query (fun _=>or_introl eq_refl) Body)
as(Warm & Final & Words & Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(state_frame ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(state_frame ent)tx a);rewrite En;exact Ha).
change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(state_frame ent)a=memory s a);now rewrite En. }
exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.

Theorem owned_catalog_mark_block_headers ceiling(s t:state 64 F) addr ret:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_headers ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query (fun E=>False_ind _(Bool.diff_true_false E)) Body)
as(Warm & Final & Words & Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(state_frame ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(state_frame ent)tx a);rewrite En;exact Ha).
change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(state_frame ent)a=memory s a);now rewrite En. }
exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qz2787.

Module Qz2788.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz13a0 Qzd65 Qz8b7 Qz8c3 Qz8f2 Qzdd9 Qz8d7 Qzcdb Qz1c6 Qz8b8 Qz54 Qz7 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz13b7 Qz1413 Qz670 Qz2787 Qz1695 Qz16aa Qz1414.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation CBefore := (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
(* P5 head seed: the owned optional account lookup keeps the tx record and the journal-target headers. *)
Theorem owned_optional_catalog_headers ceiling (s t:state 64 F) addr rv:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->
CBefore ceiling last /\forall a,contained_word tx 72 a \/ journal_header en tx a ->memory last a=memory en a) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
CBefore ceiling t /\forall a,contained_word tx 72 a \/ journal_header s tx a ->memory t a=memory s a.
Proof.
intros M Cat Q Addr Witness Run.
pose proof Cat as((hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _) & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxOwned:owns tx 72)by(apply Cover;left;right;auto).
set(P:=fun u:state 64 F=>forall a,contained_word tx 72 a \/ journal_header s tx a ->memory u a=memory s a).
assert(Lift:forall u a,P u ->journal_header s tx a ->journal_header u tx a)
by(intros u a Pu Ha;exact(header_slot_kept u s tx a Fit(fun b B=>Pu b(or_introl B))Ha)).
refine(owned_catalog_optional_observer owns (fun u=>CBefore ceiling u /\ P u)
_ _ _ s t addr rv M (conj Cat(fun _ _=>eq_refl)) Q Addr _ Run).
- intros u v Frame [Cu Pu];split;[exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
intros a A;change(memory(state_frame v)a=memory s a);rewrite Frame;exact(Pu a A).
- intros u v key Mu [Cu Pu] Query Key Mark.
destruct(owned_catalog_mark_transaction_headers bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv & Keep & Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v key r Mu [Cu Pu] Query Key Mark.
destruct(owned_catalog_mark_block_headers bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv & Keep & Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v r Here [Cu Pu] End Time;destruct(Witness u v r Here Cu End Time)as(Cv & Keep).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep a(or_introl In))(Pu a(or_introl In)))|exact(eq_trans(Keep a(or_intror(Lift u a Pu Ha)))(Pu a(or_intror Ha)))]].
Qed.
End OwnedAccountLookup.
End Qz2788.

Module Qz2789.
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
Import Qz13ba Qz13bc Qz118e Qze31 Qzdf7 Qze41 Qz621.
Import Qz1416 Qz1196 Qz11e5 Qz10aa Qz6ac.
Import Qz13b9 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qzddc Qzddd Qz64 Qz906.
Import Qz1415.
Import Qz13a0 Qz13b7 Qz13b8 Qzd65 Qze40 Qze19 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qzd64 Qz1157 Qz114e Qz8f2 Qz8d7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz5d5 Qz1c6 Qze1 Qz2ac Qze3.
Import Qzcb8 Qz1414 Qz1401 Qzcee Qzd14 Qz31b Qzd5d Qzd5e Qz7.
Import Qz8b7.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdf0 Qzd64 Qz8f2.
Import Qzdf1.
Import Qz277e Qz2788 Qz16a5 Qzdef Qz4a Qz670 Qz16a4 Qz16aa Qz1695 Qz1696 Qz159.
Import Qz1417 Qz1416 Qz1415 Qz1196 Qzd5e Qzd5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
(* P5 head seed: the owned lookups keep the tx record and the journal-target headers. *)
Theorem system_owned_optional_headers input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
reached Qz1e.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
refine(owned_optional_catalog_headers bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as GroupA.
intros a[In|Ha].
- exact(witness_keeps_tx input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a In).
- exact(witness_keeps_headers input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a Ha). }
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.

Theorem system_owned_account_headers input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\forall a,contained_word tx 72 a \/journal_header s tx a ->memory z a=memory s a).
{ apply(system_owned_optional_headers input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\(forall a,contained_word tx 72 a \/journal_header s tx a ->memory mid a=memory b a) ->Catalog t /\forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a).
{ intros [Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
intros a Sa;change(memory(state_frame t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite(Keep a Sa);exact(Saved a Sa). }
apply Lift.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B(fun _ _=>eq_refl))].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
2:{ assert(FitB:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
intros a[In|Ha];apply Keep;[destruct In;lia|].
destruct(header_above_block b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)a Group
(header_slot_kept b s tx a FitB(fun c C0=>Saved c(or_introl C0))Ha))as(h1 & H1 & _ & Hi1).
unfold Qz159.heap_ptr_at in Ptr,H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.

Theorem active_code_headers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,journal_header s tx a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run a Ha.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key_headers u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & Keep & Hd).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
destruct Ha as(j & tb & Ij & Gj & Ca).
destruct(journal_header_layout s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1 & _ & Lo1 & Hi1 & Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep;unfold segment_apart in Sep.
pose proof G as(hg & og & fg & Hg & _ & _ & _ & TxG & _).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(MemS:forall x,(w2n x+8<=w2n buf \/ w2n buf+52<=w2n x) ->memory z x=memory s x).
{ intros x X;rewrite(Around x X);exact(f_equal(fun pair=>fst pair x)Before). }
assert(Gju:gas_cell u tx j=Word tb).
{ unfold gas_cell in *;change(memory z(tx+n2w j)%w=Word tb);rewrite MemS;[exact Gj|right;rewrite frame_slot_offset by(pose proof(w2n_lt hg);lia);unfold buf in *;lia]. }
rewrite Mem,(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
change(memory z a=memory s a);apply MemS;unfold buf in *;destruct Ca,Sep;[right|left];lia.
Qed.

Theorem system_owned_ext_code_headers input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\forall a,contained_word tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(system_owned_account_headers input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(output_storage_key_binding input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(block_key_address bs))by lia.
assert(BkHi:w2n(block_key_address bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(state_frame t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a0)by(right;destruct In;lia).
exact(active_code_region_operand_tx code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(active_code_headers code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(header_slot_kept code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End Qz2789.

Module Qz278a.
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
Import Qz13bd Qz13a0 Qz118e Qze1e Qze2a Qz9a6 Qze0b Qzaa3 Qzd65 Qzd62 Qz8b7 Qzd66 Qz662 Qz8f2 Qz621 Qzdf7 Qz1c3 Qz23 Qz8b8 Qz81 Qze1 Qz2ac Qz5 Qz3 Qz1 Qz18 Qz1e Qze3 Qz54 Qz5d5 Qz1c6 Qz44f.
Import Qz13c7 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772 Qz277a.
Import words.
Import Qz13c6 Qz13c7 Qz13c8 Qz13be Qze09 Qze23 Qze10 Qze1e Qze0b Qz4e8 Qz3d2 Qz621 Qze01 Qzd65 Qzd66 Qzd62 Qz8b7 Qzdf7 Qz8f2 Qz1c3 Qz23 Qz450 Qzd4 Qz44f Qz5d5 Qz1c6 Qz8b8 Qz54 Qz2ac Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qze3 Qz1.
Import Qz13c9 Qz1685 Qz168c Qz168d Qz1690 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772 Qz277c.
Import Qz2780 Qz2789 Qz1695 Qz277e Qz670 Qzde Qz1266 Qz4a Qz277f Qz13a0 Qz4f Qz118e Qz1691 Qzd5e Qzd5d Qze51 Qze27 Qze25.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
(* P5 head seed: the delegated code lookup keeps the tx record and the journal-target headers. *)
Theorem delegated_code_txh input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
(forall a,contained_word tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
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
pose proof(catalog_message_before_at_frame_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before_pair input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
assert(TxEf:forall a0,contained_word tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(system_owned_ext_code_headers input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(pair_to_base_catalog _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(catalog_message_before_at_frame_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End Qz278a.

Module Qz278b.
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
Import Qz13bd Qz13a0 Qz118e Qze1e Qze2a Qz9a6 Qze0b Qzaa3 Qzd65 Qzd62 Qz8b7 Qzd66 Qz662 Qz8f2 Qz621 Qzdf7 Qz1c3 Qz23 Qz8b8 Qz81 Qze1 Qz2ac Qz5 Qz3 Qz1 Qz18 Qz1e Qze3 Qz54 Qz5d5 Qz1c6 Qz44f.
Import Qz13c7 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772 Qz277a.
Import words.
Import Qz13c6 Qz13c7 Qz13c8 Qz13be Qze09 Qze23 Qze10 Qze1e Qze0b Qz4e8 Qz3d2 Qz621 Qze01 Qzd65 Qzd66 Qzd62 Qz8b7 Qzdf7 Qz8f2 Qz1c3 Qz23 Qz450 Qzd4 Qz44f Qz5d5 Qz1c6 Qz8b8 Qz54 Qz2ac Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qze3 Qz1.
Import Qz13c9 Qz1685 Qz168c Qz168d Qz1690 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772 Qz277c.
Import Qz278a Qz2784 Qz16ab Qz1697 Qz2780 Qz2789 Qz1695 Qz277e Qz670 Qzde Qz1266 Qz4a Qz277f Qz13a0 Qz4f Qz118e Qz1691 Qzd5e Qzd5d Qze51 Qze27 Qze25.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
(* P5 head seed: the normal system dispatch keeps the tx record and the journal-target headers. *)
Theorem normal_dispatch_txh input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
dispatch_copy_txh post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_before_pair ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
txh_keep post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & TxGate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_before_pair ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
txh_keep s ended tx).
{ intros s At Tables Catalog Final.
destruct(final_dispatch_catalog_before_pair dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(message_tables_owning(state_frame ended)bs tx msg fence first base);now rewrite Frame.
- exact(withdrawal_catalog_before_same_frame_pair last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before).
- intros a H0;change(memory(state_frame ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart /\a<>(msg+n2w 112)%w /\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(tx_below_msg s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low & N1).
destruct(tx_below_msg s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_ & N2);auto.
- destruct(header_msg_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc & Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low & N1 & N2).
exact(final_dispatch_heap_word start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & TxCopied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- destruct(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval)as(T1 & C1 & K1).
exact(conj T1(conj C1(txh_trans post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before & TxWarm).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(delegated_code_txh input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & TxDone).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(delegated_result_catalog_before_pair dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:txh_keep done_ tail tx).
{ intros a H0.
pose proof(narrow_message_tables done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a (memory done_ a) Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(tx_below_msg done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(header_msg_layout done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(tx_below_child done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(header_child_apart done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm)) as(T1 & C1 & K1);[| |exact Eval|].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame_pair tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
+ split;[exact T1|split;[exact C1|]].
exact(txh_trans post gate ended tx Fit TxGate(txh_trans gate copied ended tx Fit TxCopied(txh_trans copied warmed ended tx Fit TxWarm
(txh_trans warmed done_ ended tx Fit TxDone(txh_trans done_ tail ended tx Fit TxTail(txh_trans tail end_arm ended tx Fit(txh_frame tail end_arm tx Frame)K1)))))).
Qed.
End Qz278b.

Module Qz278c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qz13c6 Qze24 Qze25 Qzaa3 Qz118e Qz1194 Qzd65 Qzd64 Qz8b7 Qzd66 Qze40 Qz159 Qz4f Qz1e Qz2ac Qz18 Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Import Qz13cb Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772 Qz277c.
Import Parameters.
Import Qz13cd Qz13ce Qz139a Qz118e Qz1194 Qzd65 Qzd64 Qz8b7 Qz107e Qz5d5 Qz8b1 Qzf3e Qz36d Qze45 Qz4f Qz159 Qzde Qz4a Qzd66 Qz2b5 ProtectedGlobal Qz17c Qz1 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz54 Qze3.
Import Qz13cf Qz1691 Qz173b Qz173d Qz173e Qz173f.
Import words alignment.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13bd Qze2a Qz9a6 Qzaa3 Qz662.

Import Qz13c6 Qz13c7 Qz13c8 Qz13be Qze09 Qze23 Qze10 Qze1e Qze0b Qz4e8 Qz3d2 Qz621 Qze01 Qzd65 Qzd66 Qzd62 Qz8b7 Qzdf7 Qz8f2 Qz1c3 Qz23 Qz450 Qzd4 Qz44f Qz5d5 Qz1c6 Qz8b8 Qz54 Qz2ac Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qze3 Qz1.
Import Qz13c9 Qz1685 Qz168c Qz168d Qz1690 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz277c.
Import Qz277e Qz670 Qzde Qz1266 Qz4a Qz277f Qz13a0 Qz4f Qz118e Qz1691 Qzd5e Qzd5d Qze51 Qze27 Qze25.
Import Qz277d Qz2772 Qz2780 Qz13ce Qz2784 Qz16ab Qz1697 Qz1695.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* P5 head seed: the raised delegation and the preparation handler keep the tx record and journal-target headers. *)
Lemma dispatch_copy_txh_forget {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
dispatch_copy_txh s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
dispatch_catalog_after_address_copy_pair s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros(gate & ended & Here & _ & Exit & Name & First & Warm & Guard & Cases).
exists gate,ended;refine(conj Here(conj Exit(conj Name(conj First(conj Warm(conj Guard _)))))).
destruct Cases as[L|(end_arm & key & stop & copied & last & At & _ & Tail & End & Addr & Al & Room & Group & Block & Catalog & Slot & Handle & Back & W)];[left;exact L|right].
exists end_arm,key,stop,copied,last.
refine(conj At(conj Tail(conj End(conj Addr(conj Al(conj Room(conj Group(conj Block(conj Catalog(conj Slot(conj Handle(conj Back _)))))))))))).
intro Normal;destruct(W Normal)as(warmed & fin & R & E & Fr & K & T & C & _).
exists warmed,fin;exact(conj R(conj E(conj Fr(conj K(conj T C))))).
Qed.
Theorem exceptional_delegation_txh {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->dispatch_copy_txh s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
(message_tables_owning t bs tx msg fence first owns /\ withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ txh_keep s t tx.
Proof.
intros Cover M Copy.
split;[exact(exceptional_delegation_owned_catalog_pair s t rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
Cover M(dispatch_copy_txh_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy))|].
destruct Copy as(gate & ended & Here & TxGate & Exit & Name & First & Warm & Guard & Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
destruct Cases as[(Bad & _)|(end_arm & key & stop & copied & last & At & TxCopied & Tail & End & Addr & Align & Room & Group & Block & Catalog & _ & _ & Back & _)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1 Mc) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Warm as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(txh_trans s gate t tx Fit TxGate(txh_trans gate copied t tx Fit TxCopied(txh_trans copied last t tx Fit(txh_mem copied last tx Memory)_))).
exact(txh_frame last t tx(eq_trans Exit End)).
Qed.
Theorem matched_handler_txh {F}(start h t:state 64 F) lower child bs pl rows n bo arr tx log buf cell directory floor
msg fence first rv owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
message_tables_owning h bs tx msg fence first owns ->
withdrawal_catalog_before_pair h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
txh_keep h t tx.
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(matched_handler_tables start h t lower child bs tx msg fence first owns rv
M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(matched_handler_footprint start h t lower child msg rv cleanup_catalog_keys_pair cleanup_checks_catalog_pair
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|intros a[In|Ha];[destruct(tx_below_msg h bs tx msg fence first owns a 48 Group In ltac:(lia))as(Lo & Ne);exact(Words a Lo Ne)|]].
2:{ destruct(header_msg_layout h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Ha)as(Sc & Nm).
exact(Words a ltac:(lia)(Nm 48 ltac:(lia))). }
refine(catalog_outside_message_frame_pair h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Mh Group Catalog Ptr Top Dom Byte (Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left)) (Keys _ ltac:(right;right;right;now left)) _).
intros a Older Away;apply Words.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz278c.

Module Qz278d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b5.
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
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdbd Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qzddd Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Import Qz1427 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz277c Qz277d Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772.

(* Pair (account + storage index) version of PreparationCatalogFromProcess. *)

Import Qz670 Qz8c7 Qz2780 Qz2782 Qz2784 Qz278b Qz278c Qz16ab Qz1695.
(* P5 head seed: the tx record and the journal-target headers after the fresh call of sys, kept at x. *)
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=
forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->txh_keep m x tx.
End Qz278d.

Module Qz278e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ad Qz11e5 Qz1393 Qz118b Qz1194 Qzd64 Qz8b7 Qzd65 Qzd61 Qz107e Qzdf7 Qz10aa Qz1c3 Qz6ad Qzde8 Qzde9 Qzdeb Qzdec Qz4ff Qz8cc Qz3b7 Qz3b8 Qz1c7 Qz7ca Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz23 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz159 Qz450 Qz44f Qz118e Qz184 Qzd4 Qz13ae Qzcc1 Qz4f9 Qz13af.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13b0 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c.

(* Pair (account + storage index) version of SystemCatalogAtWrapper. *)
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz670 Qz8c7.
(* P5 (A): the tx record is kept from the fresh call to the wrapper entry. *)
End Qz278e.

Module Qz278f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ad Qz11e5 Qz1393 Qz118b Qz1194 Qzd64 Qz8b7 Qzd65 Qzd61 Qz107e Qzdf7 Qz10aa Qz1c3 Qz6ad Qzde8 Qzde9 Qzdeb Qzdec Qz4ff Qz8cc Qz3b7 Qz3b8 Qz1c7 Qz7ca Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz23 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz159 Qz450 Qz44f Qz118e Qz184 Qzd4 Qz13ae Qzcc1 Qz4f9 Qz13af.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13b0 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c.

(* Pair (account + storage index) version of SystemCatalogAtWrapper. *)
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz16aa Qz1695 Qz159 Qz670 Qz8c7 Qz278e.
(* P5 head seed: the tx record and journal-target headers are kept from the fresh call to the wrapper entry. *)
End Qz278f.

Module Qz2790.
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
Import Qz13a3 Qz11e5 Qz1191 Qz1393 Qz118b Qzd64 Qz8b7 Qz13a9 Qzce6 Qz8cc Qz8c7 Qzde0 Qzbfc Qz13aa Qz13ab Qz7 Qz44f Qz1c3 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz23 Qz450 Qz10aa Qzdf7 Qz8d7.
Import Qz13ac.
Import Qze48 Qz1994 Qz1995.
Import Qz17c Qz6ad Qzd4 Qz199e Qz1525 Qz1524 Qz8cb Qz6a8 Qz6a6 Qz8c5 Qzd52 Qzd54 Qz876 Qz158 Qz184 Qz6a5 Qz88f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz13ad Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz16a3 Qz16a9 Qz16aa Qz1695 Qz1099 Qz670 Qz8c7 Qzcc9 Qzcee Qzd14.
(* P5 head seed (rollback merge): the after-ext-code step keeps the tx record and the journal-target headers from the fresh call. *)
Lemma scan_pair_forget {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp & sg & rc & zn & A & B & (C & _) & E);exists hp,sg,rc,zn;exact(conj A(conj B(conj C E))). Qed.
Theorem returning_system_catalog_after_ext_code_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
(w2n log+journal_bytes<=w2n tx /\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
(forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\gas_cell ready tx(record_offset spec)=Word p /\ root_known_empty ready p /\leaf_table_slot ready p 24(n2w 0)) /\
FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory ready a=memory m a) /\
reached body sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock ready /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog_pair ready bs pl rows n bo arr tx log buf cell directory floor /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_transaction_catalog_after_fresh_with_journal_pair start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & JournalName & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(ext_site,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys ext_site mid)in Mid.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv (proj1 Mm) Rest)as(target & Target).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:has_word ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached Qz1e.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S))) Fresh).
- exact TargetLow.
- lia. }
assert(TgtB:w2n target+8<=w2n bs)by lia.
pose proof Group as(hM & oM & fM & HM & _ & HighM & _ & TxM & _).
assert(FitM:w2n tx+72<dimword 64)by(pose proof(w2n_lt hM);lia).
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog_pair post bs pl rows n bo arr tx log buf cell directory floor) /\
(memory post target=memory sys target /\forall a,contained_word tx 72 a \/journal_header mid tx a ->memory post a=memory mid a)).
{ refine(output_active_catalog_ext_code_observe_txh bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target /\forall a,contained_word tx 72 a \/journal_header mid tx a ->memory st a=memory mid a) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>conj(eq_trans(Keep target(or_introl(conj TargetLow TgtB)))(proj1 Seen))(fun a H=>match H with or_introl In=>eq_trans(Keep a(or_intror(or_introl In)))(proj2 Seen a H) |or_intror Ha=>eq_trans(Keep a(or_intror(or_intror(header_slot_kept x mid tx a FitM(fun b B=>proj2 Seen b(or_introl B))Ha))))(proj2 Seen a H) end)) (conj FreshWord(fun a _=>eq_refl)) _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & BsG & _).
split;[exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish hp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime)(proj1 Seen))|].
intros a0 H0;rewrite <-(proj2 Seen a0 H0).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Visit AtWitness))as WOut.
destruct H0 as[In|Ha];[|exact(witness_keeps_headers input ctxt s0 k out u finish lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)res D Out WOut Tables ltac:(lia) U P Witness WTime a0
(header_slot_kept u mid tx a0 FitM(fun b B=>proj2 Seen b(or_introl B))Ha))].
destruct(output_nibble_order input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(witness_word_kept u finish a0 res(path_code _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u finish hp nib0 a0 lower res D WRoot Hp High ltac:(lia) Nib0 ltac:(lia) ltac:(lia) U P Witness WTime). }
destruct Observed as(Done & SeenPost & TxPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(ext_code_keeps_journal_count ent post _ (proj1 Mm) Call).
exact(fresh_discard_resets_count sys mid (path_code _ _ (proj1 M) _ _ At) Fresh). }
assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ pose proof At as Root;change(reached Qz1e.entry_call start(transaction_with_catalog true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap & groupOld & groupFresh & _ & _ & _ & GroupOrder & _ & _ & TxName & _).
destruct(fresh_record_geometry start sys mid M Base FreshSite Fresh)as(tx0 & stop & _ & Begin & Tname & _ & _ & _ & Rows0).
rewrite TxName in Tname;injection Tname as <-.
destruct(initialized_transaction_storage_directory start sys mid M Base FreshSite Fresh)
as(key0 & tx0 & endp & log0 & outer0 & _ & _ & _ & _ & LogOrder & _ & _ & (Tname & _ & _ & _ & _ & _ & J0 & Cap0 & _) & _).
rewrite TxName in Tname;injection Tname as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(run_keeps_key _ _ Fixed (_,sys)(path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key(strlit "journal") after_init_name Qz8c7.fresh_tx_call=true) _ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as <-.
exists ready,last,tx,log,buf,directory,floor.
split.
{ split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(ext_code_keeps_rollback_globals ent post _ (strlit "journal") (proj1 Mm) Call ltac:(cbn;tauto)).
exact Jmid. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity))).
rewrite(ext_code_keeps_rollback_globals ent post _ (strlit "journal_cap") (proj1 Mm) Call ltac:(cbn;tauto));exact Cap0. }
split;[|exact Zero].
exact(external_code_fresh_rollback_fields bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out (reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl
(conj Group(scan_pair_forget mid bs pl rows n bo arr tx log buf cell directory floor Catalog)))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P ltac:(lia) ltac:(rewrite Begin;lia)
(records_ignore_locals mid ent tx _ stop tx_rows eq_refl Rows0) Call PostTime). }
split;[exact JournalName|];
split;[intros m Fm a0 In;rewrite Fresh in Fm;injection Fm as <-;exact(TxPost a0 In)|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n sponge_frontier<=w2n bs)by lia.
assert(Order:storage_key_order bs tx)by(unfold storage_key_order;lia).
destruct(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables & Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End Qz2790.

Module Qz2791.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ad Qz11e5 Qz1393 Qz118b Qz1194 Qzd64 Qz8b7 Qzd65 Qzd61 Qz107e Qzdf7 Qz10aa Qz1c3 Qz6ad Qzde8 Qzde9 Qzdeb Qzdec Qz4ff Qz8cc Qz3b7 Qz3b8 Qz1c7 Qz7ca Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz23 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz159 Qz450 Qz44f Qz118e Qz184 Qzd4 Qz13ae Qzcc1 Qz4f9 Qz13af.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13b0 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c.

(* Pair (account + storage index) version of SystemCatalogAtWrapper. *)
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz16aa Qz1695 Qz159 Qz8c7 Qz278e.
(* P5 head seed: the tx record and journal-target headers are kept from the fresh call to the wrapper entry. *)
Import Qz16b2 Qzd52 Qze48 Qz158 Qz8c5 Qz6a5 Qz16b1 Qz4a Qz670 Qz2790.
Local Example system_constructor_rollback_globals_h:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_system_catalog_at_wrapper_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
(exists address,w2n tx+72<=w2n address /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell wrapper tx 32=Word address /\leaf_table_slot wrapper address 24(n2w 0) /\
forall off,List.In off [16;24;48;64] ->exists p,gas_cell wrapper tx off=Word p /\root_known_empty wrapper p) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory wrapper a=memory m a) /\
(forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_before_pair wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_system_catalog_after_ext_code_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & (LogOrder & Journal & Cap & Headers & Zero) & JournalName & TxReady & Ready & Ext & Exit & Cl & _ &
Front & KeyOrder & Floor & ArrBuf & Align & BufFit & Group & Catalog & Builder & target & Origin & TargetLow & TargetNear & TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & _).
assert(FitR:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(HdHp:forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n hp).
{ intros m Fm a0 Ha.
destruct(header_above_block ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a0 Group
(header_slot_kept ready m tx a0 FitR(fun b B=>TxReady m Fm b(or_introl B))Ha))as(hp1 & Hp1 & _ & Hi1).
unfold Qz159.heap_ptr_at in Ptr,Hp1;rewrite Ptr in Hp1;injection Hp1 as <-;exact Hi1. }
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(reached_domain _ _ _ _ From).
pose proof(Qz7ca.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals_keys5 as Reflected.
rewrite List.forallb_forall in Reflected.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Reflected key In)Route). }
pose proof(withdrawal_catalog_before_seed_pair ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog Ptr (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before_pair ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Mr Group Before Ptr Hn Aln ltac:(lia) Dom Byte (fun a _ H=>Keep a H) Keys)as(WGroup & WCatalog).
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg hp first ak next
Group Ptr LowMsg Dom Byte Keep (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(recover_relative_route _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M) At W)as(parent & Self & Path).
pose proof(system_body_same_entry sys parent (proj1 Ms) Self)as <-.
assert(Target:has_word wrapper(strlit "target")target).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Origin. }
pose proof(system_message_target_binding start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key [journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals_h as Checks;rewrite List.forallb_forall in Checks.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\gas_cell wrapper tx(record_offset spec)=Word p /\root_known_empty wrapper p /\leaf_table_slot wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p & Pos & Slot & Root & Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(active_peer_header_bounds ready bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp spec p Group Ptr Mem Slot)as(_ & Limit).
assert(KeepField:forall off,off+8<=88 ->gas_cell wrapper p off=gas_cell ready p off).
{ intros off H;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold gas_cell in *;rewrite Keep;[exact Slot|pose proof(tx_row_offset_fit spec Mem);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold root_known_empty in *;rewrite KeepField by lia;exact Root|split].
+ rewrite Dom;exact(proj1 Count).
+ rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat (Build_record_table 32 20 24 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(address & Pos & Slot & _ & Count).
exists address;refine(conj Pos(conj LogOrder(conj _ (conj _ (conj _ (conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off [<-|[<-|[<-|[<-|[]]]]].
+ destruct(Empty 1%nat (Build_record_table 16 20 24 32) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 2%nat (Build_record_table 24 52 56 32) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 5%nat (Build_record_table 48 32 32 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 7%nat (Build_record_table 64 52 56 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1). }
split;[exact JournalName|];
split;[intros m Fm a0 H0;rewrite Keep;[exact(TxReady m Fm a0 H0)|];destruct H0 as[In|Ha];[destruct In;lia|exact(HdHp m Fm a0 Ha)]|].
split;[intros m Fm a0 Ha;pose proof(HdHp m Fm a0 Ha);lia|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qz2791.

Module Qz2792.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz382 Qzd77 Qzd76 Qz381 Qz4a2 Qz3b3 Qz4a1 Qzdc3 Qz1003 Qz1397 Qz895 Qz3ba Qz3b8 Qze0 Qz1c6 Qzc3 Qz173 Qz1c7 Qz159 Qzddd Qz107e Qzd7f Qz8b8 Qz1da Qzf0 Qz891 Qzd4 Qz7ca Qz1 Qz2ac Qz4a Qz63 Qz4f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qze3 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1398 Qze48 Qz17c.

Example wrapper_catalog_globals_keys8:
forallb(fun k=>forallb(Qz17c.entry_ok k in_alloc)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

(* P5 head seed: keeping bal_idx_stor, the four catalog globals and the three journal globals. *)
Theorem ordinary_wrapper_result_path_keys8 {F}(s t:state 64 F) msg ptr packet:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached message_wrapper s frame_results post /\state_frame post=state_frame mid /\
has_word post(strlit "out")packet /\evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),last) /\
state_frame t=state_frame last /\has_word en(strlit "msg")msg /\w2n msg+176<=w2n packet /\
table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)
as(route & last & Path & Visit & Slots & E).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route)in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(returns_local_sound (strlit "out") route_site ltac:(vm_compute;reflexivity) route last _ out Out E). }
injection Ret as <-.
destruct(ordinary_route_result_path route last packet msg (path_code _ _ C _ _ Visit) Out Arg
(system_guard_on_return route last msg ptr _ Arg Read Low E) E)
as(en & mid & frame & post & Enter & Body & EnFrame & Message & At & Frame & Bind & Results).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(message_buffer_allocated s t (ValWord packet) C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold heap_ptr_at in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(output_prefix_heap s route route_site packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:heap_ptr_at en stop)
by(change(heap_ptr_at(state_frame en) stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)
by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(state_frame en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(prefix_keeps_key key(Reflected key In) s route route_site packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(reached_domain _ _ _ _ Full).
- exact(Qz7ca.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(state_frame en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qz2792.

Module Qz2793.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz139e Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qze40 Qzd65 Qz1194 Qz118e Qz13a0 Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.

Import Qz13a1 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b.

(* Pair (account + storage index) version of WrapperPacketReservation. *)

Import Qz1399 Qz670 Qz4a.

(* ordinary_wrapper_packet_reservation_pair also keeping the 72-byte transaction record from the process
   result to the wrapper result (frame_results writes only the result packet past msg+176). *)
Import Qz2792 Qz16b3 Qze48.
(* P5 head seed: the packet reservation keeps the empty rollback fields too. *)
Theorem ordinary_wrapper_packet_reservation_txr {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
empty_rollback_fields s tx log address ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
empty_rollback_fields en tx log address /\
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
message_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before_pair en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(message_tables_owning mid bs tx msg fence first(add_interval owns packet stop) ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning t bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(ordinary_wrapper_result_path_keys8 s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(active_catalog_older_frame_before_pair s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Catalog Heap Top Align Span Dom Byte (fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(empty_rollback_fields_older_frame s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) packet address Group Heap Dom Keep (fun key In=>Keys key ltac:(cbn in In|-*;tauto)) Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Span96|split;[exact Reservation|split;[exact Retained|]]]]]]].
split;cycle 1.
{ intros a(Lo & Hi).
pose proof Tables as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TxF & FM & MF & _).
change(memory(state_frame t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite frame_slot_offset in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(frame_results_avoid post last packet a(ValWord packet)(path_code _ _ (proj1 M) _ _ ResultAt)Out Away Result).
change(memory(state_frame post)a=memory(state_frame mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:message_tables_owning post bs tx msg fence first(add_interval owns packet stop)).
{ change(message_tables_owning(state_frame post)bs tx msg fence first(add_interval owns packet stop));rewrite Post;exact Mt. }
pose proof(withdrawal_catalog_before_same_frame_pair mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(wrapper_results_keep_catalog_pair post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) packet (w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _) ltac:(lia)
(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first(add_interval owns packet stop));rewrite Final;exact Lt.
- exact(withdrawal_catalog_before_same_frame_pair last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qz2793.

Module Qz2794.
Import Qz1765.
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
Import Qz670.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdbd Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qzddd Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13b1 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d.

(* Pair (account + storage index) version of SystemCatalogAtProcess. *)

Import Qz278e Qz8c7 Qzddd Qz159.

(* returning_system_catalog_at_reserved_process_with_journal_pair also exporting the transaction record
   keep from the process result to the wrapper result. *)
Import Qz278f Qz1695.
(* P5 head seed: the tx record and journal-target headers are kept to the process entry. *)
Import Qz2791 Qz2793 Qz16b3 Qze48 Qzd52.
Theorem returning_system_catalog_at_reserved_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,empty_rollback_fields process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
message_warm_order process msg /\has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before_pair process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before_pair returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop.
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
pose proof(initialized_message_warm_order input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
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
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0 & old0 & fresh0 & Ptr0 & _ & _ & _ & TxFit0 & _).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qz159.heap_ptr_at in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW & oW & fW & wW & HW & _ & _ & _ & _ & _ & MF & FH & _).
assert(hW=packet)by(unfold Qz159.heap_ptr_at in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:state_frame fin=state_frame last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(message_warm_order_frame wrapper process msg ltac:(pose proof(w2n_lt packet);lia) _ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a [Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(bind_same _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep(conj Fit Span96))))))))))))))))))))).
Qed.
End Qz2794.

Module Qz2795.

Import Qz13b2.
Import Qz1082.
Import Qze15.
Import Qzd65.
Import Qze14.
Import Qz6f5.
Import Qz6b4.
Import Qze43.
Import Qz450.
Import Qz897.
Import Qzbfc.
Import Qzd7f.
Import Qze11.
Import Qzddd Qz4f Qz4a.
Import Qz159.
Import Qzdbe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qzef Qzde.
Import Qz3b5 Qz896 Qz5fa Qz895 Qze1 Qz8af Qz899 Qze3 Qz23 Qz5d5 Qz330 Qz1da Qz2ea Qz2e0 Qz3b4 Qz54.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdbd Qz8b2 Qzd76 Qz3b6 Qz3b8 Qz4a6 Qzd4.
Import Qzd64 Qzddb Qzde9 Qz2b5 Qz2ac.
Import Qz13b3.
Local Opaque evaluate guest_table.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Local Opaque guest_table guestAst evaluate.

(* ProcessOpenReturnFrame with bal_idx_stor among the opening keys. *)
Definition opening_catalog_names_jstor:=map strlit ["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts";"bal_idx_stor";"journal_n";"journal";"journal_cap"].

Example opening_catalog_names_kept_jstor:forallb opening_group_key opening_catalog_names_jstor=true.
Proof. vm_compute;reflexivity. Qed.

Lemma process_heap_after_open_jstor input ctxt s0 k lower s t frame msg hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last /\state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/ i=160 ->exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart) ->message_warm_handle after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(post2 & Same2 & Frame2);rewrite Run in Same2;injection Same2 as <-.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz81.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
destruct(opened_root_heap_words input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg Bm Sized)as(Link & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(opening_uses_clock e mid _ Body)as Spent.
pose proof(opening_entry_arenas start e (lower+1) M (declaration_base _ _ _ D) Prior Saved AtOpen ltac:(unfold after in Tm;cbn [set_var set_locals clock]in Tm;lia))as Arena.
destruct(open_preserves_arenas e mid _ (path_mapped _ _ _ _ M AtOpen) Arena Body Logic.I)as(h & fp & sp & (_ & _ & S) & _ & _ & Lo & Bound & ScratchHi & _).
pose proof(proj1(frame_open_record_order e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply (f_equal (fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_warm_handle input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab Sized Bm Slot Tabs).
Qed.

Lemma active_process_open_read_frame_and_globals_jstor input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp & old & fresh & H & Al & Hi & _).
destruct(process_heap_after_open_jstor input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg (proj1 Fields) H Al Hi Run Time)
as(after & last & At & Ev & Cut & Exit & Cur & Names & Layout & Packet & Link & Keep & Fr & Keys & Handles).
assert(Env:empty_message after msg te).
{ destruct Fields as(Sized & OrderEnv & Cell & Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold gas_cell;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(message_access_handles s bs tx msg fence first _ Warm)]].
Qed.
End Qz2795.

Module Qz2796.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b3 Qz118b Qze25 Qz139c Qzd66 Qze40 Qzd64 Qz8b7 Qz1194 Qz118e Qz184 Qz4a Qzd65 Qz159 Qzddd Qze11 Qz8af Qz8b2 Qz899 Qzdbd Qz3b4 Qz1da Qzdfe Qz107e Qz5d5 Qz1c6 Qz54 Qz1 Qzd4 Qz23 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b4 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz277c Qz277d Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772.

(* Pair (account + storage index) version of ProcessOpenCatalog. *)

Import Qz2795 Qz16b3 Qze48.
(* P5 head seed: opening the system child keeps the empty rollback fields. *)
Theorem process_open_before_message_pair_rollback input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
empty_rollback_fields s tx log address ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
empty_rollback_fields after tx log address /\
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_before_pair after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(narrow_message_tables s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(active_process_open_read_frame_and_globals_jstor input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) D U P Site Name Empty Group Run Time)
as(after & last & At & Body & Exit & Cur & (Child & Message) & Layout & Packet & Field & Env & Active & hp & Frame & Keys & Handles).
pose proof(message_before_frame s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(system_recipient_inputs_frame s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Keys;cbn;tauto).
assert(IndexS:FLOOKUP(globals after)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(apply Keys;cbn;tauto).
pose proof(owned_catalog_heap_frame_before_pair s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index IndexS) as Owned.
destruct Frame as [Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first).
{ intros [MappedSlot W];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact W|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter & Final).
assert(MessageFields:forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i).
{ intros i Offset;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
assert(Kept:empty_rollback_fields after tx log address).
{ apply(empty_rollback_fields_older_frame s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) hp address Group Hp Domain Keep);[|exact Old].
intros key I;apply Keys;cbn in I|-*;tauto. }
exists after,last;split;[exact Kept|];split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem process_open_preserves_owned_tx_rollback input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
empty_rollback_fields s tx log address ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
empty_rollback_fields after tx log address /\
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_before_pair after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
destruct(process_open_before_message_pair_rollback input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address
D U P Cover Site Name Empty Tables Recipient Catalog Old Run Time)as(after & last & Kept & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact Kept|];split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);split;[intros a Bound;apply Keep;lia|exact Keep].
Qed.
End Qz2796.

Module Qz2797.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import Qze47 Qze04 Qz139c Qzd66 Qz107e Qz118e Qzd65 Qzd64 Qz8b7 Qze40 Qz8b1 Qzddd Qz159 Qz3b4 Qz1da Qz7ca Qz55 Qze3 Qz54 Qz1c7 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz13ca Qz1691 Qz173b Qz173d Qz173e Qz173f.
Import Qzd54 Qz17c Qz1e Qz1c3 Qze3 Qz81.
(* P5 head seed: the prepared launch also inherits the globals of the depth result; the journal pointer and capacity are fixed after output_init. *)
Theorem prepared_owned_catalog_after_child_pair_g {F}(after finish final:state 64 F) child
bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
journal_child_exit false after finish final (ValWord child) ->
active_child finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->
message_tables_owning finish bs tx msg fence first owns ->
withdrawal_catalog_before_pair finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish /\globals launch=globals finish.
Proof.
intros Cover (launch & At & Data & Run) Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(reached_domain _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(Qz7ca.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Top:heap_ptr_at launch hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(owned_catalog_heap_frame_pair finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Names)
(f_equal(fun g=>FLOOKUP g(builder_index_name true))Names))as(Warm & Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold active_child;now rewrite Names|]]].
exact(conj Warm(conj Before(conj Mem Names))).
Qed.

Lemma fixed_journal_pair {F}(start out x y:state 64 F) p q:
code start=guest_table ->reached Qz1e.entry_call start output_init out ->reached output_init out p x ->reached output_init out q y ->
FLOOKUP(globals x)(strlit "journal")=FLOOKUP(globals y)(strlit "journal") /\FLOOKUP(globals x)(strlit "journal_cap")=FLOOKUP(globals y)(strlit "journal_cap").
Proof.
intros C Out X Y;pose proof(path_code _ _ C _ _ Out)as Co.
destruct journal_globals_fixed as[(_ & CJ)(_ & CC)].
split.
- rewrite(proj2(reached_keeps_key _ _ CJ output_init out _ x Co ltac:(vm_compute;reflexivity) X)).
rewrite(proj2(reached_keeps_key _ _ CJ output_init out _ y Co ltac:(vm_compute;reflexivity) Y));reflexivity.
- rewrite(proj2(reached_keeps_key _ _ CC output_init out _ x Co ltac:(vm_compute;reflexivity) X)).
rewrite(proj2(reached_keeps_key _ _ CC output_init out _ y Co ltac:(vm_compute;reflexivity) Y));reflexivity.
Qed.
End Qz2797.

Module Qz2798.
Import Qz2781.
Import Qz1765.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b5.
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
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdbd Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qzddd Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Import Qz1427 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz277c Qz277d Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772.

(* Pair (account + storage index) version of PreparationCatalogFromProcess. *)

Import Qz670 Qz8c7 Qz2780 Qz2782 Qz2784 Qz278b Qz278c Qz16ab Qz1695.
(* P5 head seed: the tx record and the journal-target headers after the fresh call of sys, kept at x. *)
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=
forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->txh_keep m x tx.
Import Qz2794 Qz2796 Qz2797 Qz1700 Qz13a3 Qz1c6 Qz1c7 Qz16b3 Qze48 Qzd52 Qz1c3.
Theorem preparation_catalog_from_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv (Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
(exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,empty_rollback_fields process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
fresh_keep_h sys process tx /\
(forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
message_warm_order process msg /\has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before_pair process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
Publish tx log buf directory msg fence first floor packet stop mid returned) ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,
empty_rollback_fields after tx log address /\fresh_keep_h sys after tx /\
has_word after(strlit "msg")msg /\message_warm_order after msg /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(exists mid returned,state_frame mid=state_frame tailfin /\state_frame before=state_frame returned /\Publish tx log buf directory msg fence first floor packet stop mid returned) /\
(journal_child_exit false after after tailfin (ValWord child) /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached process_child_tail after prepared launch /\launch_rollback_seed launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ code_value,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached process_child_tail after dispatch_body dispatch /\
withdrawal_catalog_before_pair dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot dispatch msg 152 first /\
reached dispatch_body dispatch after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised val,end_) /\
state_frame ended=state_frame end_ /\state_frame finish=state_frame ended /\
journal_child_exit raised after finish tailfin (ValWord child) /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\leaf_table_slot post msg 152 first /\
message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
dispatch_catalog_after_address_copy_pair post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before_pair finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\launch_rollback_seed launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before_pair tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
message_warm_order tailfin msg /\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(FreshRun:exists m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m)).
{ pose proof Run as R0;change(evaluate(transaction_with_catalog true,sys)=(Some(panSem.Return rv),fin))in R0;rewrite checked_transaction_fresh_prefix in R0.
destruct(returning_sequence Qz8c7.fresh_tx_call _ _ _ _ eq_refl R0)as(m & Fm & _);exists m;exact Fm. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& (address & PFields) & JournalName & TxP & HdMsg & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & WarmProcess & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_tx_rollback input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns address
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C PFields Process Time)
as(after & tailfin & AFields & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock & BelowMsg).
assert(TxAfter:fresh_keep_h sys after tx).
{ intros m Fm a H0;rewrite BelowMsg;[exact(TxP m Fm a H0)|].
destruct H0 as[In|Ha];[pose proof Warm as(h0 & o0 & f0 & w0 & _ & _ & _ & _ & TF0 & FM0 & _);destruct In;lia|exact(HdMsg m Fm a Ha)]. }
pose proof G as(hG & oG & fG & HG & _ & _ & _ & TxG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hG);lia).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:gas_cell after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target /\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr & Low & High & To & _);rewrite TargetAtChild in To;injection To as <-;auto. }
pose proof AFields as(_ & _ & AZ & AJ & AC & _).
assert(WarmA:message_warm_order after msg).
{ change(w2n msg+176<=w2n(theWord(gas_cell after msg 152)) /\w2n(theWord(gas_cell after msg 152))+88<=w2n(theWord(gas_cell after msg 160))).
rewrite !MessageFields by lia;exact WarmProcess. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AFields|];split;[exact TxAfter|];split;[exact Msg|];split;[exact WarmA|split;[exact JournalName|]].
split;[exact(reached_trans _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(system_prepare_dispatch_with_outcome_pair after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)
as[Skip|(raised & dispatch & ended & val & finish & (Dispatch & Eval & End & Journal & Ev & Field & Recipients & W & Group & Gr & Catalog & FirstDispatch & FinishChild & JournalStable & (depth & Prep & Depth & DepthData & DepthDispatch & DispatchFrame)) & RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(prepared_owned_catalog_after_child_pair_g after after tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Skip (proj1(proj2 Layout)) Ma eq_refl eq_refl Wa Ca)
as(launch & AtLaunch & LaunchRun & ActiveChild & Tables & Bound & Memory & LNames).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & Flag & _).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
assert(LJ:launch_journal_fields launch log).
{ destruct(fixed_journal_pair start out launch after _ _ (proj1 M) Out(reached_trans _ _ _ _ _ _ After AtLaunch) After)as(EJ & EC).
unfold launch_journal_fields;rewrite EJ,EC;split;[rewrite LNames;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)).
assert(LS:launch_rollback_seed launch tx log address).
{ destruct FreshRun as(m0 & Fm0).
exact(seed_from_after m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(reached_domain _ _ _ _ AtLaunch) LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]]]].
split.
- unfold dispatch_startup_fields,gas_cell in *;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(DispatchTime:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(reached_return_time _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->dispatch_order dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(reached_return_time _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(opened_slot_order_at_dispatch start after depth dispatch lower child _ M
(declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))
ltac:(lia) Layout Depth DepthData DepthDispatch).
destruct(frame_record_room child (proj1 Layout))as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168 (N.le_refl _))as SlotOrder.
destruct(system_dispatch_recipient_owned_txh input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out (reached_trans _ _ _ _ _ _ After Dispatch) Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout) Ev Field Recipients W SlotOrder Order ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gr Catalog (FirstDispatch(FirstChild First)) U P Eval DispatchTime)
as(post & end_ & code_value & Post & Continue & Return & Message & Code & New & NewCatalog & FirstPost & HandlePost & WarmPost & KeepOrder & TxRecip).
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ Dispatch Post))as MapPost.
assert(TxPost:fresh_keep_h sys post tx).
{ intros m Fm.
refine(txh_trans m after post tx Fit(TxAfter m Fm)(txh_trans after dispatch post tx Fit(txh_mem after dispatch tx _)TxRecip)).
rewrite(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(dispatch_through_delegation_copy_txh post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Message (proj1 Layout) HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before_pair finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\launch_rollback_seed launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(normal_dispatch_txh input ctxt s0 k out sys dispatch ended post end_ lower val
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ltac:(lia) ltac:(lia) Front Order D Out Site AtDispatch Post U P
ltac:(rewrite Run;exact Cut) DispatchTime (proj1 Layout) Ev Field Eval Return Cover Copy)as(Tables & Final & TxEnded).
assert(TablesFinish:message_tables_owning finish bs tx msg fence first owns).
{ change(message_tables_owning(state_frame finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(withdrawal_catalog_before_same_frame_pair ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(state_frame finish));rewrite End;exact(mapped_preserved _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain & _ & Byte & _).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(state_frame finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(reached_domain _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(state_frame finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(Qz7ca.reached_byte_order _ _ _ _ Dispatch). }
destruct(prepared_owned_catalog_after_child_pair_g after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)
as(launch & AtLaunch & LaunchRun & ActiveChild & LaunchTables & LaunchCatalog & Memory & LNames).
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md (proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(narrow_message_tables dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:leaf_table_slot dispatch child 112 msg).
{ split;[exact(scalar_frame_access dispatch child 112 Md (proj1 Layout) ltac:(lia) eq_refl)|exact Field]. }
destruct(system_dispatch_startup_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first D (reached_trans _ _ _ _ _ _ Out Site) AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells (proj1 Layout) LinkSlot W Recipients WarmDispatch Order Front SlotOrder (DispatchSlots 112 ltac:(lia)) Eval)
as(ChildPtr & Transfer & CodeField).
assert(SameOperand:gas_cell dispatch msg 104=gas_cell after msg 24).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & _).
unfold gas_cell in *.
rewrite(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr & _ & _ & _ & _ & _ & Flag & _).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite <-SameOperand]]. }
assert(LJ:launch_journal_fields launch log).
{ destruct(fixed_journal_pair start out launch after _ _ (proj1 M) Out(reached_trans _ _ _ _ _ _ After AtLaunch) After)as(EJ & EC).
unfold launch_journal_fields;rewrite EJ,EC;split;[rewrite LNames;change(FLOOKUP(globals finish)(strlit "journal_n")=Some(ValWord(n2w 0)));rewrite JournalStable;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a H0;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended);exact(txh_trans m post ended tx Fit(TxPost m Fm)TxEnded a H0)).
assert(LS:launch_rollback_seed launch tx log address).
{ destruct FreshRun as(m0 & Fm0).
exact(seed_from_after m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(reached_domain _ _ _ _ AtLaunch) LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a H0;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended);exact(txh_trans m post ended tx Fit(TxPost m Fm)TxEnded a H0)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]]]].
split.
- unfold dispatch_startup_fields,gas_cell in *;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:gas_cell dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(system_dispatch_startup_operand input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first target D (reached_trans _ _ _ _ _ _ Out Site) AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells (proj1 Layout) LinkSlot W Recipients WarmDispatch Order Front SlotOrder (DispatchSlots 112 ltac:(lia)) Eval Target DispatchTarget)as Operand.
unfold gas_cell in *;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before_pair tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
message_warm_order tailfin msg /\fresh_keep_h sys tailfin tx).
{ intro Exn;subst raised.
destruct(exceptional_delegation_txh post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Copy)as((Tables & Bound) & TxE).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler & done_ & H & HandlerFrame & Handler & EndTail & Names & Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:message_tables_owning handler bs tx msg fence first owns).
{ change(message_tables_owning(state_frame handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(withdrawal_catalog_before_same_frame_pair end_ handler bs pl rows n bo arr tx log buf cell directory floor _
FromCode Bound)as HandlerCatalog.
assert(HandlerChild:active_child handler child)
by(change(active_child(state_frame handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(reached_return_time _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(matched_handler_txh start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first
(ValWord child) owns Cover M (declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout) HandlerChild HandlerMsg (Snap JournalStable) HandlerGroup HandlerCatalog Handler)
as(AfterHandler & AfterCatalog & TxH).
split.
- change(message_tables_owning(state_frame tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- split;[exact(withdrawal_catalog_before_same_frame_pair done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog)|].
split.
{ assert(OrderD:message_warm_order dispatch msg).
{ apply(warm_frame_slots after dispatch msg);[|exact WarmA].
intros i _;unfold gas_cell;rewrite(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(exceptional_warm_order post end_ val bs tx msg fence first owns MapPost Message WarmPost Continue
(KeepOrder OrderD))as OrderE.
assert(OrderH:message_warm_order handler msg).
{ change(message_warm_order(state_frame handler)msg);now rewrite FromCode. }
change(message_warm_order(state_frame tailfin)msg);rewrite EndTail.
exact(handler_warm_order start handler done_ lower child msg (ValWord child) bs tx fence first owns
M (declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout) HandlerChild HandlerMsg (Snap JournalStable) HandlerGroup Handler OrderH). }
intros m Fm;exact(txh_trans m post tailfin tx Fit(TxPost m Fm)(txh_trans post end_ tailfin tx Fit TxE
(txh_trans end_ handler tailfin tx Fit(txh_frame end_ handler tx FromCode)(txh_trans handler done_ tailfin tx Fit TxH(txh_frame done_ tailfin tx EndTail))))). }
exists raised,dispatch,ended,val,finish,post,end_,code_value;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj(dispatch_copy_txh_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy)(conj Finished Exceptional)).
Qed.
End Qz2798.

Module Qz2799.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz139e Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qze40 Qzd65 Qz1194 Qz118e Qz13a0 Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.

Import Qz13a1 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b.

(* Pair (account + storage index) version of WrapperPacketReservation. *)

Import Qz1399 Qz670 Qz4a.

(* ordinary_wrapper_packet_reservation_pair also keeping the 72-byte transaction record from the process
   result to the wrapper result (frame_results writes only the result packet past msg+176). *)
Import Qz2792 Qz16b3 Qze48.
(* P5 head seed: the packet reservation keeps the empty rollback fields too. *)
Import panProps.
Import finite_map.
Import Qz139e Qz139d Qz2b5 Qz381.

(* ordinary_wrapper_packet_reservation_txr also exporting the domain, byte order and every word outside the 96-byte packet window. *)
Theorem ordinary_wrapper_packet_keep {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
empty_rollback_fields s tx log address ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
empty_rollback_fields en tx log address /\
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\table_heap_frame s en packet stop /\
message_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before_pair en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(message_tables_owning mid bs tx msg fence first(add_interval owns packet stop) ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning t bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory t a=memory mid a) /\
memaddrs t=memaddrs mid /\be t=be mid /\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(ordinary_wrapper_result_path_keys8 s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(active_catalog_older_frame_before_pair s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Catalog Heap Top Align Span Dom Byte (fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(empty_rollback_fields_older_frame s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) packet address Group Heap Dom Keep (fun key In=>Keys key ltac:(cbn in In|-*;tauto)) Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
assert(AllKeep:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a).
{ intros a Away.
change(memory(state_frame t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(frame_results_avoid post last packet a(ValWord packet)(path_code _ _ (proj1 M) _ _ ResultAt)Out Away Result).
change(memory(state_frame post)a=memory(state_frame mid)a);now rewrite Post. }
assert(DomT:memaddrs t=memaddrs mid /\be t=be mid).
{ destruct(evaluate_invariants _ _ _ _ Result)as(D1 & _ & E1 & _);split.
- change(memaddrs(state_frame t)=memaddrs(state_frame mid));rewrite Final;first[rewrite<-Post|rewrite Post];
change(memaddrs last=memaddrs post);first[exact D1|exact(eq_sym D1)].
- change(be(state_frame t)=be(state_frame mid));rewrite Final;first[rewrite<-Post|rewrite Post];
change(be last=be post);first[exact E1|exact(eq_sym E1)]. }
assert(KeysT:(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k)).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals(state_frame mid))k);rewrite Final;first[rewrite<-Post|rewrite Post];
change(FLOOKUP(globals last)k=FLOOKUP(globals post)k).
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) post last _ (path_code _ _ (proj1 M) _ _ ResultAt) Result). }
split;cycle 1.
{ split;[|exact(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT)))].
intros a(Lo & Hi).
pose proof Tables as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TxF & FM & MF & _).
change(memory(state_frame t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite frame_slot_offset in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(frame_results_avoid post last packet a(ValWord packet)(path_code _ _ (proj1 M) _ _ ResultAt)Out Away Result).
change(memory(state_frame post)a=memory(state_frame mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:message_tables_owning post bs tx msg fence first(add_interval owns packet stop)).
{ change(message_tables_owning(state_frame post)bs tx msg fence first(add_interval owns packet stop));rewrite Post;exact Mt. }
pose proof(withdrawal_catalog_before_same_frame_pair mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(wrapper_results_keep_catalog_pair post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) packet (w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _) ltac:(lia)
(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first(add_interval owns packet stop));rewrite Final;exact Lt.
- exact(withdrawal_catalog_before_same_frame_pair last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qz2799.

Module Qz279a.
Import Qz1765.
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
Import Qz670.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdbd Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qzddd Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13b1 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d.

(* Pair (account + storage index) version of SystemCatalogAtProcess. *)

Import Qz278e Qz8c7 Qzddd Qz159.

(* returning_system_catalog_at_reserved_process_with_journal_pair also exporting the transaction record
   keep from the process result to the wrapper result. *)
Import Qz278f Qz1695.
(* P5 head seed: the tx record and journal-target headers are kept to the process entry. *)
Import Qz2791 Qz2793 Qz16b3 Qze48 Qzd52.
Import Qz2794 Qz2799.
Import finite_map.
Import Qz139d.

(* returning_system_catalog_at_reserved_process_txh_rollback exporting the wrapper's domain, byte order and every word outside the packet window. *)
Theorem returning_system_catalog_at_reserved_process_txh_packet input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,empty_rollback_fields process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
message_warm_order process msg /\has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before_pair process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before_pair returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid /\be returned=be mid /\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k).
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
pose proof(initialized_message_warm_order input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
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
destruct(ordinary_wrapper_packet_keep wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame_pair call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots))))))) R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Reservation & Pc & Finish & TxKeep & KeepAll).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0 & old0 & fresh0 & Ptr0 & _ & _ & _ & TxFit0 & _).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qz159.heap_ptr_at in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW & oW & fW & wW & HW & _ & _ & _ & _ & _ & MF & FH & _).
assert(hW=packet)by(unfold Qz159.heap_ptr_at in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:state_frame fin=state_frame last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(message_warm_order_frame wrapper process msg ltac:(pose proof(w2n_lt packet);lia) _ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a [Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(bind_same _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep KeepAll)))))))))))))))))))).
Qed.
End Qz279a.

Module Qz279b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Import Qz278d.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13b5.
Import Qz1427.
Import Qz1428 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz277c Qz277d Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772.

(* Pair (account + storage index) version of SystemCatalogPreparationOutcome. *)

Import Qz670.

(* returning_system_catalog_preparation_outcome_pair also keeping the transaction record from the child
   tail result to the incorporation entry (the Publish step). *)
Import Qz2798 Qz2794 Qz1700 Qz16b3.

Import Qz279a Qz2799.
Import finite_map.
Import Qz139d.

(* The Publish step from the child tail result to the incorporation entry keeps the domain, the byte order and every word outside the 96-byte packet window. *)
Theorem publish_packet_keep input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child before packet,
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
memaddrs before=memaddrs tailfin /\be before=be tailfin /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun (tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before_pair returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid /\be returned=be mid /\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k)).
destruct(preparation_catalog_from_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit
(returning_system_catalog_at_reserved_process_txh_packet input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address & AF & TA & MsgA & WarmA & Journal & A & T & B & OutWord & R & Ef & Cl & Target & Lo & Hi & Op & Saved & Geo & (mid & returned & Mid & Frame & Result & _ & Dom & Byte & Keep & KeysR) & Cases).
exists after,tailfin,child,before,packet.
refine(conj A(conj T(conj B(conj OutWord _)))).
split;[|split;[|split]].
- change(memaddrs(state_frame before)=memaddrs(state_frame tailfin));rewrite Frame,<-Mid;exact Dom.
- change(be(state_frame before)=be(state_frame tailfin));rewrite Frame,<-Mid;exact Byte.
- intros a0 A0;change(memory(state_frame before)a0=memory(state_frame tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0).
- intros key K;change(FLOOKUP(globals(state_frame before))key=FLOOKUP(globals(state_frame tailfin))key);rewrite Frame,<-Mid;exact(KeysR key K).
Qed.
End Qz279b.

Module Qz279c.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.
Import words.
Import panProps.
Import Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import asm.
Import Qz327 Qz328 Qz8c Qzef Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz4a5.
Import Qz32b.
Import Qz18 Qz63 Qz76.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import asm.
Import Qz327 Qz328 Qz8c Qzef Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz32b.
Import Qz42.
Import Qz4f9 Qz318 Qz4a6 Qz3b7 Qz3b8 Qz44a.

(* Determinism of lexical routes. *)
Import Qz176d Qz5ff Qz13d0.

(* The incorporate-then-mark site is reached at most once inside one process_unchecked_system_transaction
   invocation: a relative lexical route with exclusions, then follows_det. *)
Example inc_closed:forallb(excluded_entry system_incorporate_site sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint inc_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],Seq a b=>system_incorporate_site p &&excludes_site system_incorporate_site sys_allowed a &&excludes_site system_incorporate_site sys_allowed b
|seq_first::r,Seq a b=>negb(system_incorporate_site p) &&excludes_site system_incorporate_site sys_allowed b &&inc_check r a
|seq_second::r,Seq a b=>negb(system_incorporate_site p) &&excludes_site system_incorporate_site sys_allowed a &&inc_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(system_incorporate_site p) &&inc_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(system_incorporate_site p) &&sys_allowed f &&inc_check r b
|_,_=>false end.
Definition inc_route_edges:=spine_route system_incorporate_site(function_body guestFn_process_unchecked_system_transaction).
Example inc_route_checked:inc_check inc_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\
route_distinct inc_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\system_incorporate_site system_incorporate_then_mark=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem inc_sound {F} ds:forall p(s w:state 64 F) q,inc_check ds p=true ->code s=guest_table ->reached p s q w ->system_incorporate_site q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[inc_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end.
destruct(reach_first _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(child_code _ _ _ _ C Step)as Ct.
inversion Step;subst;
match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(reach_first _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _] end;
apply negb_true_iff in Chk;congruence. }
pose proof(child_code _ _ _ _ C Step)as Ct.
destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end;
inversion Step;subst;
try(exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ inc_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(excluded_reach _ _ inc_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Theorem incorporate_site_unique {F}(sys w1 w2:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark w1 ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark w2 ->w1=w2.
Proof.
intros C R1 R2;destruct inc_route_checked as(Chk & Dst & Mk).
exact(follows_det _ _ _ _ _ _ C Dst(inc_sound _ _ _ _ _ Chk C R1 Mk)(inc_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End Qz279c.

Module Qz279d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Import Qz278d.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13b5.
Import Qz1427.
Import Qz1428 Qz1685 Qz168c Qz168d Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d Qz173e Qz276b Qz276c Qz276d Qz276e Qz168e Qz168f Qz2773 Qz2774 Qz2775 Qz2776 Qz2777 Qz2778 Qz2779 Qz277a Qz277b Qz277c Qz277d Qz25c2 Qz276f Qz173c Qz173f Qz2770 Qz2771 Qz2772.

(* Pair (account + storage index) version of SystemCatalogPreparationOutcome. *)

Import Qz670.

(* returning_system_catalog_preparation_outcome_pair also keeping the transaction record from the child
   tail result to the incorporation entry (the Publish step). *)
Import Qz2798 Qz2794 Qz1700 Qz16b3.

Import Qz279a Qz2799.

Import Qz279c Qz13d3 Qz26ea.
Import finite_map.
Import Qz139d.

(* The Publish keep transfers to any child-tail and incorporation witnesses of the same system body run. *)
Theorem publish_keep_transfer {F}(sys after tailfin before after2 tailfin2 before2:state 64 F)(child child2 packet packet2:word 64):
code sys=guest_table ->
reached body sys process_child_tail after ->evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached body sys system_incorporate_then_mark before ->has_word before(strlit "out")packet ->
reached body sys process_child_tail after2 ->evaluate(process_child_tail,after2)=(Some(panSem.Return(ValWord child2)),tailfin2) ->
reached body sys system_incorporate_then_mark before2 ->has_word before2(strlit "out")packet2 ->
memaddrs before2=memaddrs tailfin2 ->be before2=be tailfin2 ->
(forall a,(forall i,i<96 ->a<>(packet2+n2w i)%w) ->memory before2 a=memory tailfin2 a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before2)k=FLOOKUP(globals tailfin2)k) ->
memaddrs before=memaddrs tailfin /\be before=be tailfin /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros Code A T B O A2 T2 B2 O2 D2 E2 K2 G2.
assert(Ea:after2=after)by exact(unique_system_preparation sys after2 after Code
(reached_trans _ _ _ _ _ _ A2(child_tail_preparation_site after2))(reached_trans _ _ _ _ _ _ A(child_tail_preparation_site after))).
subst after2;rewrite T in T2;injection T2 as Ec Et;subst tailfin2.
assert(Eb:before2=before)by exact(incorporate_site_unique sys before2 before Code B2 B);subst before2.
unfold has_word in O,O2;rewrite O in O2;injection O2 as Ep;subst packet2.
exact(conj D2(conj E2(conj K2 G2))).
Qed.
End Qz279d.

Module Qz279e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz273e Qz2697 Qz273d Qz107e Qz8b7 Qz116d Qzd62 Qz271f Qz1819 Qz1801 Qz1783 Qzf0d Qz670 Qzc08 Qz159.
Open Scope N_scope.
Import alignment.

Import Parameters.

(* Only arrays above the message need dynamic protection. If all the
   segments are still in the input prefix this premise is vacuous. *)
Definition scan_high_obligations {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources item :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(forall p k,scan_high_arrays msg item p k ->
(forall b len,scan_live_regions s sources b len ->segment_apart b len p k) /\
forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b len,instance_segments ix b len ->segment_apart b len p k) /\
runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>indexed_storage_scan_ownership X s dir packet h ps rs zs /\
forall p k,scan_high_arrays msg item p k ->catalog_protected_region ps rs zs p k).

Lemma scan_data_high {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
scan_cache_data s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
((exists p k,scan_high_arrays msg item p k) ->
scan_high_obligations s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item) ->
beacon_scan_body s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Check.
refine(scan_data_entry s ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item Loop Data Name _ _).
- intros b len H;exact(proj1(Check(ex_intro _ b(ex_intro _ len H)))b len H).
- intros Hit;exact(proj2(Check Hit)).
Qed.
End Qz279e.

Module Qz279f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz273e Qz2697 Qz107e Qz1052 Qz1 Qz18 Qz81 Qz171c Qzf0d Qz5 Qz670 Qzc08 Qz1e Qz178f Qz11bd Qz11c0 Qz159 Qzc06 Qz4f Qzc0d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem scan_data_alloc {F}(initial s t:state 64 F)hp buf ret bs msg ix ws pl X item:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial (index_record_alloc true) s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->w2n msg+176<=w2n hp ->
aligned 3 buf ->has_word s(strlit "kb")buf ->
scan_cache_data s ws bs pl msg X item ->witness_storage_cache s hp ws item ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,instance_segments ix b len ->w2n bs<=w2n b /\ segment_apart buf 64 b len) ->
apart_from(instance_segments ix)item ->
evaluate(index_record_alloc true,s)=(Some(panSem.Return ret),t) ->
scan_cache_data t ws bs pl msg X item /\ (forall top,heap_ptr_at t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T MH Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun (b:word 64) len=>(b=n2w 88 /\len=w2n bs-88) \/scan_high_arrays msg item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [(-> & ->)|(J & _)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_ & _ & _ & _ & Start & _ & Str & R).
exact(table_contents_segments s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->segment_apart b n buf 64).
{ intros b n [(-> & ->)|(_ & A)];[left;change(w2n(n2w 88:word 64))with 88;lia|right;lia]. }
assert(Index:storage_index_live s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w [[(-> & ->)|(J & _)]|(-> & ->)] S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(apart_instances _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:index_live_at hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(live_alloc initial (index_record_alloc true) s hp buf Z M Base Root Valid Work ltac:(lia) ltac:(lia) Align Low s t ret(reached_root _ _)K Entry Run)as(Final & Keep).
split.
2:{ intros top Ptr;destruct Final as(q & Q & _ & Grow & _).
unfold heap_ptr_at in Ptr,Q;rewrite Ptr in Q;injection Q as <-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW & Placed & Slot & Width & Older & Ready & Loc & High).
assert(Dz:scan_cache_data s ws bs pl msg Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(scan_cache_data_kept s t ws bs pl msg Z item L D Byte Keep Early Dz)
as(_ & New & S1 & _ & _ & R1 & _).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.
End Qz279f.

Module Qz27a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz272f Qz273f Qz273e Qz2697 Qz670 Qz159 Qz11d0 Qz4f Qzc0d.
Open Scope N_scope.

Lemma scan_data_prefix {F}(s t:state 64 F)ws bs pl msg X item h top:
88<=w2n pl ->w2n ws+40<=w2n bs ->
heap_ptr_at s h ->heap_ptr_at t top ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
scan_cache_data s ws bs pl msg X item ->witness_storage_cache s h ws item ->
scan_words s t bs msg item ->
scan_cache_data t ws bs pl msg X item /\witness_storage_cache t top ws item.
Proof.
intros L End Ptr Now G Data Cache (Dom & Byte & Early & Words & Grow).
pose proof Data as(PW & _ & _ & _ & _ & _ & Loc & High).
split.
- refine(scan_data_extend t ws bs pl msg (scan_high_arrays msg item) X item _ (fun b len J _=>High b len J)).
refine(scan_cache_data_kept s t ws bs pl msg _ item L Dom Byte _ Early
(scan_data_extend s ws bs pl msg X (scan_high_arrays msg item) item Data(fun b len J _=>J))).
intros b len a (J & A);exact(Words b len a J A).
- refine(witness_cache_segment_frame s t h top ws item Cache (Grow h top Ptr Now) Dom Byte G _).
intros b len a [(-> & ->)|J] C.
+ unfold contained_word in C;apply Early;lia.
+ destruct(Loc b len J)as[(P & E)|A].
* unfold contained_word in C;apply Early;lia.
* exact(Words b len a J A C).
Qed.
End Qz27a0.

Module Qz27a1.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz2732 Qz107e Qz1052 Qz8b7 Qz2f2 Qz3 Qz17c Qz450 Qzd62 Qz44f Qz23 Qz455 Qz18 Qz8e9 Qz2ac Qz5d5 Qz1067 Qz31e Qz81 Qz54 Qzc54 Qze3 Qz670 Qzc08 Qz1e Qz1073 Qz1ef6 Qz1077 Qz159 Qz4f.
Open Scope N_scope.

Import Qz1f29 Qz11c8 Qz11be Qz26ef Qz273e Qz2697 Qz20f6 Qz17d3 Qzc06 Qz1f31 Qzc0d.

Theorem scan_miss_index input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item X st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp st ->(forall b len,instance_segments st b len ->w2n bs<=w2n b) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
scan_cache_data s ws bs pl msg X item ->apart_from(instance_segments st)item ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) /\
instance_ready t top st /\apart_from(instance_segments st)next /\
witness_storage_cache t top ws next /\scan_cache_data t ws bs pl msg (read_mark_regions s t X) next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB Bs BM MH Named Live Floor Work Ready
(PW & Placed & _ & _ & _ & _ & Loc & High) Gap Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(scan_cache_miss input ctxt s0 k sys s t lower hp ws item ret pl bs msg X Decl Sys At U Pair Work H Ready Bs Limit PW BM MH Placed Loc High Run Time)
as(Pt & h & next & Hp & New & Locations & Carry & Updated).
unfold heap_ptr_at in Hp;rewrite P in Hp;injection Hp as <-.
destruct Live as(BaseSt & W & Wide & Live).
pose proof(table_contents_segments s hp _ _ _ _ Live BaseSt Wide)as Bounds.
exists top,next;refine(conj P(conj Al'(conj Span(conj _ (conj _ (conj(Carry _ Gap Bounds)(conj New _))))))).
- rewrite(run_keeps_key _ _(proj1 storage_index_global_closed)(after_storage_mark,s)(proj1 Ms)ltac:(vm_compute;reflexivity) _ _ Run);exact Named.
- refine(conj BaseSt(conj W(conj Wide _))).
refine(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live(proj1 Span)W eq_refl D Byte _).
pose proof(cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower _ Decl Sys At U Pair H Limit Work Ready Gap ltac:(rewrite Run;exact Time))as Sites.
intros b len a Part C;pose proof(Bounds b len Part);pose proof(Floor b len Part);pose proof C as(L & E).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower (instance_segments st) Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Sites|exact Run|exact Time].
- destruct New as(_ & Slot & Width & Older & R).
exact(conj PW(conj Pt(conj Slot(conj Width(conj Older(conj(ex_intro _ top R)(conj Locations Updated))))))).
Qed.
End Qz27a1.

Module Qz27a2.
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
Import Qz273e Qz273f Qz279f Qz27a0 Qz27a1 Qz272e Qz2731 Qz272f Qz1051 Qz3 Qz17c Qz17d3 Qz1 Qz450 Qz44f Qz23 Qz2704 Qze2e Qz18 Qz2ac Qz5d5 Qz1067 Qz81 Qz8b8 Qz11c8 Qz54 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz889 Qz11d0 Qz11c0 Qz159 Qz1631 Qzc0d.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Theorem scan_data_return input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
aligned 3 buf ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
has_word en(strlit "addr")addr ->indexed_transaction_address en tx addr ->
scan_reservation en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
scan_cache_data en ws bs pl msg X item ->heap_ptr_at en hp ->witness_storage_cache en hp ws item ->
w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
exists next,scan_cache_data t ws bs pl msg (read_mark_regions en t X) next.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx R Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(declaration_base _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _) & _);lia. }
refine(scan_completed_data en t ws bs pl msg X item addr buf rv Me L ltac:(lia) BM Data Key KB Run _).
intros u last Hit LocalK Ev E Cl.
pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->heap_ptr_at z h ->scan_words en z bs msg item ->
scan_cache_data z ws bs pl msg X item /\witness_storage_cache z h ws item).
{ intros p z h Site H Words.
refine(scan_data_prefix en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) index_body en p z (proj1 Me) ltac:(vm_compute;reflexivity) Site)). }
destruct(reserved_scan_path en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia) K ArgIx R Hit)
as[(R1 & Words)|(before & mid & val & Seen & (R1 & Words) & Mark & Exit)];
destruct R1 as(Named & Size & Live & Loc & Gap & Order & (h & os & fs & ws0 & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & Bs & _) & _);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia);
assert(Floor:forall b len,instance_segments st b len ->w2n bs<=w2n b /\segment_apart buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl J))as(A0 & _ & _ & Away);split;[lia|exact Away]).
- destruct(Prefix _ _ _ Hit H Words)as(DataU & CacheU).
destruct(scan_data_alloc start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia) BM ltac:(lia)
Align LocalK DataU CacheU Named Size (Live h H) Floor Gap Ev)as(Final & _).
exists item;exact(scan_data_extend last ws bs pl msg X _ item Final(fun b len _ J=>or_introl J)).
- destruct(Prefix _ _ _ Seen H Words)as(DataB & CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(reached_return_time _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd] in Clock.
destruct(scan_miss_index input ctxt s0 k sys before mid bs pl msg h nib lower val ws item X st D Sys Site U Pair H Al Low Lim
ltac:(now rewrite Eq) ltac:(lia) ltac:(lia) Bs ltac:(lia) ltac:(lia) Named (Live h H) (fun b len J=>proj1(Floor b len J))
Work CacheB DataB Gap Mark ltac:(lia))as(top & next & P & Al' & Grow & Name' & Live' & Gap' & WC & DM).
assert(Pu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal (@globals 64 _) Exit);rewrite <-Gu in Name'.
destruct(scan_data_alloc start u last top buf rv bs msg st ws pl (read_mark_regions before mid X) next M Base Root Pu Al' (proj2 Grow) ltac:(lia) L PL ltac:(lia) BM ltac:(lia)
Align LocalK (scan_data_frame mid u ws bs pl msg _ next L Exit DM)(witness_cache_frame_eq mid u top ws next Exit WC)
Name' Size (Qz11c0.ready_frame mid u top st Exit Live') Floor Gap' Ev)as(Final & G).
exists next;refine(scan_data_extend last ws bs pl msg _ _ next Final _).
intros b len _ [J|(J & Wide & From & To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
+ intros q Q;exact(N.le_trans _ _ _ (proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
+ intros q Q;apply(N.le_trans _ _ _ (To top P));apply G.
change(heap_ptr_at(state_frame last)q);rewrite <-E;exact Q.
Qed.
End Qz27a2.

Module Qz27a3.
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
Import Qzd65 Qz273e Qz27a2 Qz2725 Qz273d Qz273a Qz2737 Qz2738 Qz1051 Qz8b7 Qz271a Qz3 Qz17d3 Qz1 Qzd62 Qz44f Qz271d Qz1819 Qz2704 Qzdf7 Qz5d5 Qz81 Qzed2 Qz5 Qz1e Qz17e7 Qz181a Qz2114 Qz10e4 Qz1631 Qzc0d.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Lemma scan_data_geometry {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data en ws bs pl msg X item ->
beacon_scan_body en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
scan_cache_geometry en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Name (_ & _ & (_ & Slot) & _ & _ & (h & Live) & _) (w & r & Geometry).
assert(Ready:exists top,witness_storage_cache en top w r).
{ destruct Geometry as[(_ & W)|( (top & _ & W) & _)];[exists bs|exists top];exact W. }
destruct Ready as(top & N & (_ & SlotR) & _ & _ & R).
rewrite Name in N;injection N as <-.
assert(item=r).
{ apply(reusable_address_unique en h top item r(fresh_instance_is_reusable _ _ _ Live)(fresh_instance_is_reusable _ _ _ R)).
rewrite Slot in SlotR;now injection SlotR. }
now subst r.
Qed.
End Qz27a3.

Module Qz27a4.
Import list.
Import pan_commonProps.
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
Import Qzd65 Qz107e Qzd5a Qzd4 Qz170d Qzc0c Qzed2 Qz6f5 Qz16af Qz15c5 Qz17e4 Qze99 Qze97 Qz1844 Qzf0d Qz180e Qz670 Qzc08 Qz271b Qz181a Qz26f1 Qz26fc Qz6a5 Qz159 Qz10e4 Qz170a.
Open Scope N_scope.
Import Qz273a Qz1819 Qz17e7 Qz11bd Qz1783 Qz54 Qz4a Qz1321 Qz17fc Qz1765.
Import Qz1e46.
Lemma scan_headers_frame {F}(s t:state 64 F)msg:
state_frame t=state_frame s ->scan_headers s msg ->scan_headers t msg.
Proof.
intros E H hp ix P N R.
change(heap_ptr_at(state_frame t)hp)in P;change(instance_ready(state_frame t)hp ix)in R.
change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)))in N.
rewrite E in P,N,R;destruct(H hp ix P N R)as(A & M & W).
split;[change(protected_warm_headers(state_frame t)msg ix);rewrite E;exact A|split;[exact M|]].
intros ws q Bind J Q.
change(List.Forall2(represents_block_row(state_frame t)msg)message_access_rows ws)in Bind.
rewrite E in Bind;exact(W ws q Bind J(reusable_ready_frame t s hp q(eq_sym E)Q)).
Qed.

Lemma scan_headers_at_mid {F}(s:state 64 F)msg dir buf:
named_storage_index_span s dir buf ->w2n buf<=w2n msg ->message_warm_order s msg ->scan_headers s msg.
Proof.
intros Span B (M & K) hp ix H N R;split;split.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J p w S;right;pose proof(Span hp ix H N R p w S).
pose proof(warm_header_after_message s msg ws Bind M K q J);lia.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J Q b n p w I S;right;pose proof(Span hp ix H N R p w S).
pose proof(warm_header_after_message s msg ws Bind M K q J);pose proof(reusable_table_start s hp q b n Q I);lia.
Qed.

Lemma scan_message_words {F}(s t:state 64 F)msg:
w2n msg+176<=dimword 64 ->
(forall a,contained_word msg 176 a ->memory t a=memory s a) ->
forall spec,List.In spec message_access_rows ->gas_cell t msg(record_offset spec)=gas_cell s msg(record_offset spec).
Proof.
intros Fit W spec [<-|[<-|[]]];unfold gas_cell;apply W;unfold contained_word;cbn[record_offset];rewrite frame_slot_offset by lia;lia.
Qed.

Lemma scan_headers_kept {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
owns_kept X u v ->
indexed_storage_loop_state u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
account_scan_workspace u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(builder_index_name true)=FLOOKUP(globals u)(builder_index_name true) ->
scan_headers u msg ->scan_headers v msg.
Proof.
intros Keep(Initial & Cov & _ & _)(_ & _ & _ & _ & Cover)Nt P hp' ix H' G' I'.
destruct Initial as(Runtime & hu & parts & records & zones & o0 & f0 & ix0 & Hu & Dir & B0 & T0 & G0 & Strong & Span & Name & Width & Start & Ready & Rest).
destruct Rest as(_ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & Size & Rst & Cst) & _).
assert(Eix:ix=st).
{ apply(unchanged_row_header_identity u v hu hp' st ix(fresh_instance_is_reusable u hu st Rst)(fresh_instance_is_reusable v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) C). }
subst ix.
destruct(P hu st Hu Nx Rst)as((M & W) & _ & Whole).
destruct(runtime_group_snapshot u bs tx msg fence first hu owns Runtime Hu)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
pose proof Runtime as(h1 & o1 & f1 & w1 & Ph1 & _ & Max & BsFit & TxFit & FM & MF & FH & _).
assert(WordEq:forall a,contained_word msg 176 a ->memory v a=memory u a).
{ intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_introl C))))as(b & n & Xb & D);exact(Keep b n a Xb D). }
split;split;[exact M| |exact M|].
intros warm q Bind J b len S.
destruct(bound_row_address_origin u v msg _ _ _ Warm Bind
(scan_message_words u v msg ltac:(pose proof(w2n_lt h1);lia) WordEq)q J)as(r & I & E).
rewrite E;exact(W ws r Warm I b len S).
intros warm q Bind J Q b len p w Iq S.
destruct(bound_row_address_origin u v msg _ _ _ Warm Bind
(scan_message_words u v msg ltac:(pose proof(w2n_lt h1);lia) WordEq)q J)as(r & I & E).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;now right).
pose proof(proj1(proj1 Gr r InR))as R.
assert(q=r).
{ apply(unchanged_row_header_identity u v hu hp' r q R Q E).
intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a
(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ (table_address r)(ex_intro _ 88
(conj InR(conj(or_introl(conj eq_refl eq_refl))C)))))))))as(z & k & Jz & D).
exact(Keep z k a Jz D). }
subst q;exact(Whole ws r Warm I R b len p w Iq S).
Qed.
End Qz27a4.

Module Qz27a5.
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
Import Qz2617 Qz2212 Qz2618 Qz21f9 Qz2680 Qz8b7 Qz3 Qz3c9 Qz1a9 Qz4a Qzde Qz8b1 Qzd52 Qz18 Qz2c Qz2ac Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz5 Qz1010.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Definition band_sites main (start:state 64 F) lower ws:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Step x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->setter_band x z ws bs.

Theorem destruct_tree_band main (start t:state 64 F) lower ev rec ws:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs<=scratchStart ->lower<=clock(snd(evaluate(main,start))) ->
destruct_sites s bs pl rows n bo arr tx log buf address msg fence first lo kb main start lower ->
band_sites main start lower ws ->
evaluate(frame_dispatch_call,s)=(None,t) ->setter_band s t ws bs.
Proof.
intros Map Live Site Fetch Fe Gap Lo Roof Time Writers Keep Call q Lq Hq.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Outside:handler_outside ev rec q).
{ pose proof Fe as(Base & End & _).
change(w2n ev+280<=2965299200)in End.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;try cbn in I;lia);
[cbn in I|];lia. }
refine(proj2(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec q
Live Site Fetch M Fe Gap Outside _ Call)).
intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
set(P:=fun x:state 64 F=>Step x /\memory x q=memory s q).
enough(Done:P y)by exact(proj2 Done).
refine(destruct_flow h y ev P r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z _ Move (Old & Q);split.
+ exact(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+ exact(eq_trans(proj2(proj2(proj2 Move))q ltac:(lia)) Q).
- intros site f args x p ls rt v z Name At Here (Old & Q) En Eval Bound;split.
+ exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound).
+ exact(eq_trans(Keep h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound q Lq Hq)Q).
- split;[|exact(f_equal(fun x:state 64 F=>memory x q)Eq)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Layout.
End Qz27a5.

Module Qz27a6.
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
Import Qz1c09 Qz20b0 Qz2617 Qz2638 Qz20fe Qz1f38 Qz181e Qz21ab Qz21ad Qz20f8 Qz2515 Qz1f39 Qz8b7 Qz3 Qz44f Qz1a9 Qz8b1 Qz1aac Qzd52 Qz133e Qz18 Qz1da Qz5d5 Qz81 Qze3 Qz5 Qz1e.
Import Qz20fa Qz269b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cache_placement_step {F}(s t:state 64 F)bs:=
forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_placed t ws bs.

Theorem destruct_storage_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
cache_placement_step s t bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders (Loc & Marks & _) Good Keep Layout.

destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(destruct_layout_preserved s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj (conj X(conj C(fun _ _=>eq_refl)))(conj (conj (proj1(proj1 X)) L)Ix))) (Loc ev E) Order Fetch Call)as Step.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)
as(ws & item & items & Placed & Gap0 & Common & Prefix).
destruct(Step ws item items Placed Gap0 Common Prefix)as(PostRows & PostCache).
destruct Layout as(w & row & _ & Work & PW & _ & Position & Original & _).
destruct(live_cache_unique s ws item w row (proj1 Prefix)(proj1 Original))as(-> & ->).
exists ws,item,items;exact(conj Work(conj PW(conj (Keep ws item (proj1 Prefix) Placed)
(conj Position(conj PostCache(conj (proj1 Gap0) PostRows)))))).
Qed.
End Qz27a6.

Module Qz27a7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz2619 Qz27a5 Qz2617 Qz2637 Qz2634 Qz261a Qz262f Qz27a6 Qz261b Qz181e Qz21ab Qz21ad Qz20f7 Qz22eb Qz1f39 Qz1f3a Qz8b7 Qzd4 Qz3 Qz1899 Qz44f Qz1a9 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz11c8 Qz5 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem destruct_placement input ctxt s0 k sys t lower root stack ev rec tail l a b:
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
(forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
band_sites s bs pl rows n bo arr tx log buf address msg fence first lo kb main sys lower ws) ->
cache_placement_step s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Band ws item Live Placed.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof Layout as(w & row & _ & Work & _ & _ & _ & Prefix & _).
destruct(live_cache_unique s ws item w row Live(proj1 Prefix))as(-> & ->).
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
assert(Bounds:88<=w2n ws /\w2n ws+40<=w2n bs).
{ destruct Live as(hp & _ & _ & _ & Base & _ & (_ & Sl) & _ & A & _).
destruct Placed as(u & v & _ & tab & _ & _ & _ & _ & SlotWs & Bound & _).
unfold gas_cell in Sl;rewrite SlotWs in Sl;injection Sl as Id;rewrite Id in Bound.
change sourceBase with 2701131776 in Base;lia. }
assert(Roof:w2n bs<=scratchStart).
{ destruct Prefix as(_ & _ & _ & h & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n h<=scratchStart)in Max;lia. }
intros q Lq Hq.
refine(destruct_tree_band s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec ws
M (proj1 St) Site Fetch Fr Gap (executing_stack_floor s ev rec St) Roof Time _ (Band ws (proj1 Bounds)(proj2 Bounds)Work) Run q ltac:(lia) Hq).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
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
Qed.
End Sites.
End Qz27a7.

Module Qz27a8.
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

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruct_warm_band ws (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band x z ws bs.
Proof.
intros M B At Here En Run Low End.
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
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(gas_cell y msg 152=Word(table_address peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(reusable_address_unique y hp hp a peer (proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:apart_from (fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0 (-> & ->) Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(warm_address_keeps_segment y z ev hp a _ v (n2w 88)(w2n bs+80-88) Mx Act
(conj (scalar_frame_access y ev 168 Mx Fr ltac:(lia) eq_refl) S168) Key(proj1 Row)Hp Lim Run
ltac:(now change(w2n(n2w 88:word 64))with 88)
ltac:(lia) ltac:(change(w2n(n2w 88:word 64))with 88;lia)
(proj1(apart_as_segments _ _)Away _ _ (conj eq_refl eq_refl)) q _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Warm.
End Qz27a8.

Module Qz27a9.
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
Import Qz1e51 Qz1cfc Qz2617 Qz24c5 Qz2253 Qz24cb Qz22eb Qz182f Qz2680 Qz1f39 Qz26b6 Qz105f Qz10d5 Qzd54 Qz8b7 Qz3 Qz17c Qz1 Qz450 Qz44f Qz1a9 Qz32a Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz18 Qzdf7 Qz2ac Qz5d5 Qz8eb Qze1 Qz31e Qz1d56 Qz81 Qz11c8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_packet_band ws input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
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
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->setter_band en t ws bs.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Low Top Work.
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
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(proj2(proj2(transfer_move_protected ws sys input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Sys Site Low Top Work Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0))).
Qed.

Theorem destruct_move_band ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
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
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces boot ws ->setter_band x z ws bs.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Low Top Work.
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
exact(move_packet_band ws input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Layout U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
Low Top Work).
Qed.
End Qz27a9.

Module Qz27aa.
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
Import Qz1cfc Qz2617 Qz2212 Qz2249 Qz2630 Qz21fe Qz2217 Qz21ad Qz24d3 Qz22eb Qz2680 Qz1f39 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_band ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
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
Step x ->setter_band x z ws bs.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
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

destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo boot ev kb Layout Good Ev)
as(w & item & L0 & Placed & Gap0 & Seed & Pref0).
destruct(Old w item L0 Placed Gap0 Seed Pref0)as(_ & _ & _ & _ & hp & old & fresh & warm & (H & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q Low Top.
refine(emitter_older_word input ctxt initial k y z ev hp v q D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex H Max ltac:(lia) _ Call).
refine(separated_vector_frame s y ev rec l q Packet Fr Slot Header _ _).
- change(w2n hp<=scratchStart)in Max;lia.
- intros data cap Data Size Small Heap.
destruct(proj1(proj1 Good) ev Ev l data cap Slot Data Size Small Heap)as(Above & _);left;lia.
Qed.
End Qz27aa.

Module Qz27ab.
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
Import Qz1cfc Qz220a Qz224d Qz224a Qz2615 Qz2617 Qz2212 Qz2249 Qz24e2 Qz2217 Qz181e Qz21ad Qz24d7 Qz24d3 Qz24d5 Qz22eb Qz182f Qz2585 Qz2680 Qz1f39 Qz1f3a Qz105f Qz101e Qz8b7 Qz2f2 Qzd4 Qz3 Qz17c Qz1369 Qz3e4 Qz44f Qz1a9 Qzde Qz1376 Qz8b1 Qz23 Qzd52 Qz1b3d Qz18 Qz649 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz3d2 Qz31e Qz81 Qz54 Qz1981 Qze3 Qz1828 Qz5 Qz12ab Qz1010 Qz1e Qz149 Qzd3 Qz159 Qz173.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem deletion_call_band {F} ws(start s h x t:state 64 F) pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>destruct_layout_step s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->preserves_reservations s x bs tx msg fence first ->Q x ->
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
setter_band x t ws bs.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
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
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Es)
as(w & item & L0 & Placed & Gap0 & Seed & Prefix).
destruct(Old w item L0 Placed Gap0 Seed Prefix)as(_ & _ & _ & _ & ptr & old & fresh & warm & (Now & _ & _ & BT & TF & FM & MF & FH & _) & _).
intros a Low Top.
refine(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
_ _).
- exists ptr;split;[exact Now|lia].
-
intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) base len Seg)as(Own & Above);left;lia.
Qed.

Theorem destruct_deletion_band ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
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
Step x ->setter_band x z ws bs.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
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
exact(deletion_call_band ws boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call).
Qed.
End Qz27ab.

Module Qz27ac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz2619 Qz27a5 Qz2617 Qz2637 Qz2634 Qz261a Qz262f Qz27a6 Qz261b Qz181e Qz21ab Qz21ad Qz20f7 Qz22eb Qz1f39 Qz1f3a Qz8b7 Qzd4 Qz3 Qz1899 Qz44f Qz1a9 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz11c8 Qz5 Qz1e.
Import Qz27a7 Qz27a8 Qz26aa Qz27a9 Qz27aa Qz27ab.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem destruct_placed input ctxt s0 k sys t lower root stack ev rec tail l a b:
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
cache_placement_step s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
refine(destruct_placement s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l a b D Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run _).
intros ws Low Top Work.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(destruct_warm_band s bs pl rows n bo arr tx log buf msg fence first Before After ws
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low Top).
- exact(destruct_alive_band ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Low Top Work).
- exact(destruct_getter_band ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Low Top Work).
- exact(destruct_move_band ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Low Top Work).
- exact(destruct_emit_band ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_deletion_band ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qz27ac.

Module Qz27ad.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qzc0c Qz54 Qz6aa Qzebc Qzeed.
Import Qz24dc Qz24dd Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Lemma peer_reads {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
read_peers s t bs tx msg ->memaddrs t=memaddrs s ->
beacon_reads s bs tx msg ->beacon_reads t bs tx msg.
Proof.
intros (h0 & _ & _ & _ & H0 & _) R P Dom
((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).

assert(Move:forall base off h r,read_peer bs tx msg base off ->
gas_cell s base off=Word(table_address r) ->truncate_row s h r ->
gas_cell t base off=Word(table_address r) /\truncate_row t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E & Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite <-E in Slot.
pose proof(peer_location t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,read_peer bs tx msg msg off ->linked_slot s msg off ->linked_slot t msg off).
{ intros off K L stop Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(L h0 H0)as(r & Slot & Tr);exists r;exact(Move msg off h0 r K Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold read_peer;auto 6) (proj2 Sc) Rc)as(S & T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+ destruct(Move tx 8 ha a ltac:(unfold read_peer;auto 6) (proj2 Sa) Ra)as(S & T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+ destruct(Move bs 72 hb b ltac:(unfold read_peer;auto 6) (proj2 Sb) Rb)as(S & T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[unfold read_peer;auto 6|exact Aa].
- apply Link;[unfold read_peer;auto 6|exact Ak].
Qed.
End Qz27ad.

Module Qz27ae.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qzc0c Qz54 Qz6aa Qzebc Qzeed.
Import Qz24dc Qz24dd Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz27ad Qz184a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition pinned_reads {F}(origin x:state 64 F)bs tx msg:Prop:=
beacon_reads x bs tx msg /\
forall off,off=152 \/off=160 ->gas_cell x msg off=gas_cell origin msg off.

Lemma pinned_frame {F}(origin x y:state 64 F)bs tx msg:
state_frame y=state_frame x ->pinned_reads origin x bs tx msg ->pinned_reads origin y bs tx msg.
Proof.
intros E (R & K);split;[exact(beacon_reads_frame x y bs tx msg E R)|].
intros off I;change(gas_cell(state_frame y)msg off=gas_cell origin msg off);rewrite E;exact(K off I).
Qed.

Lemma pinned_peers {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
read_peers s t bs tx msg ->memaddrs t=memaddrs s ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros A B P D (R & K);split;[exact(Qz27ad.peer_reads s t bs pl rows n bo arr tx log builder msg fence first A B P D R)|].
intros off I;rewrite(proj1(P msg off (or_intror(or_intror(conj eq_refl I)))));exact(K off I).
Qed.
End Qz27ae.

Module Qz27af.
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
Import Qzd65 Qz182f Qz256e Qz3 Qz17c Qz1 Qz1884 Qz2ee Qz3e4 Qz1a9 Qz2c2 Qzde Qz8b1 Qz473 Qz18 Qz2c Qz10 Qze93 Qz81 Qzf19 Qz54 Qz1576 Qz165f Qze97 Qz1828 Qz5 Qz1c5c Qz1c5d Qzc Qze63.
Import Qz27ae Qz24dd.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.


Lemma simple2_reads_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
let Q:=fun y=>(runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\pinned_reads a y bs tx msg) /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
(runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\pinned_reads a y bs tx msg)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->pinned_reads a out bs tx msg /\active_child out ev /\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros Live Site Fetch M Fe Gap Low Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (I & St).
split.
{ exact(conj(runtime_msg_state_frame x y bs pl rows n bo arr tx log builder msg fence first SF (proj1 I))
(pinned_frame a x y bs tx msg SF (proj2 I))). }
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals a)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code a);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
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
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Pcl z (set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))as(I & E & C & _);exact(conj (proj2 I)(conj E C)).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
assert(Qu:Q u).
{ split.
- destruct(peers_low bs pl rows n bo arr tx log builder msg fence first z z u
(peers_frame bs pl rows n bo arr tx log builder msg fence first z z (proj1 Qz) eq_refl) D B
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto) ltac:(intros p H0;apply Words;lia))as(Ru & Peers).
exact(conj Ru(pinned_peers a z u bs pl rows n bo arr tx log builder msg fence first (proj1 Qz) Ru Peers D (proj2 Qz))).
- destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont";strlit "evm_empty"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(K & _).
split;[unfold active_child;rewrite K by (cbn;auto);exact Ez|].
split;[rewrite K by (cbn;auto);exact Cz|].
destruct Bz as(w & W0);exists w;rewrite K by (cbn;auto);exact W0. }
destruct(Pcl u out End Qu)as(I & E & C & _);exact(conj (proj2 I)(conj E C)).
Qed.
End Qz27af.

Module Qz27b0.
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
Import Qz1f12 Qz2617 Qz2212 Qz2618 Qz182c Qz184b Qz107e Qz8b7 Qz3 Qz17c Qz1 Qz1884 Qz2ee Qz3c8 Qz3e4 Qz1a9 Qz2c2 Qzde Qz8b1 Qzd52 Qz473 Qz18 Qz2c Qz2ac Qz10 Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz1576 Qz165f Qz5 Qz1c5c Qz1c5d Qz1010 Qzc.
Import Qz1848 Qz27ae Qz24dd Qz27af Qze97.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Context (head:state 64 F)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Inv:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (F:=F)).
Local Abbreviation Both:=(fun x=>Inv x /\Step x).

Definition destruct_catalog_sites main (start:state 64 F) lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Both x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Both z /\replay_extension x z bs tx msg.

Theorem destruct_catalog_flow main (start t:state 64 F) lower ev rec:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->destruct_catalog_sites main start lower ->
(forall x,Step x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first) ->
Inv s ->evaluate(frame_dispatch_call,s)=(None,t) ->Inv t /\replay_extension s t bs tx msg.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Tables Initial Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->Both y /\replay_extension s y bs tx msg).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
refine(destruct_flow h y ev (fun u=>Both u /\replay_extension s u bs tx msg) r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z Mx Move ((Gx & Old) & Re);split.
2:{ refine(replay_trans s x z bs tx msg Re _).
pose proof(peers_operand bs pl rows n bo arr tx log builder msg fence first x x z Move
(peers_frame bs pl rows n bo arr tx log builder msg fence first x x (Tables x Old) eq_refl))as(Rz & Peers).
intros Rx;exact(pinned_peers x x z bs pl rows n bo arr tx log builder msg fence first
(Tables x Old) Rz Peers (proj1(proj2 Move)) (conj Rx(fun _ _=>eq_refl))). }
split.
+ exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Move Gx).
+ exact(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
- intros site f args x p ls rt v z Name At Here (Px & Re) En Call0 Bound.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px En Call0 Bound)as(Pz & Ext).
exact(conj Pz(replay_trans s x z bs tx msg Re Ext)).
- split;[|exact(replay_frame s h bs tx msg Eq)].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Initial)|].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op simple2_ops)by(right;now left).
split.
2:{ intros Rs.
refine(proj1(simple2_reads_dispatch op Kind main start s t ev rec bs pl rows n bo arr tx log builder msg fence first
Live Site Fetch M Fe Gap Lo _ Call)).
intros h y r Hit Eq Run Good.
destruct(Body h y r Hit Eq Run Good)as((_ & Old) & Ext).
exact(conj(Tables y Old)(Ext Rs)). }
set(Q:=fun y:state 64 F=>Inv y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(proj1(proj1(Body h y r Visit Eq Eval Good)))|].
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
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z (set_locals(locals s)z) eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t Fin).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z last Mz Dom Be Keys _ _ Qz).
+ set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (builder_index_name true) allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Exec);vm_compute;reflexivity.
+ intros q Bound;apply Words;lia.
Qed.
End Layout.
End Qz27b0.

Module Qz27b1.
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
Import Qz18d Qz1c6 Qz1cfc Qz182c Qz184b Qz1f16 Qz1f00 Qz8b7 Qzd4 Qz3 Qz1 Qzf11 Qzd7b Qz4a Qzde Qz8b1 Qz18 Qz1374 Qz3d2 Qz54 Qz6f5 Qz679 Qz1cfb Qz5 Qzc08 Qz149 Qzd3 Qz159 Qzebc Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Lemma warm_address_catalog {F}(head s t:state 64 F) ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit Before Low O After Init.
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
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t (eq_trans EndFrame Inner)).
exact(beacon_warm_catalog head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr (n2w 1) rv Men
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init) Before Low O After (or_introl S152)
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) Hp (or_intror(conj High Fit)) eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma warm_after_catalog {F}(head s t:state 64 F) ev r hp addr c ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit Before Low O After Init.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u Inner).
exact(warm_address_catalog head en fin ev r hp addr rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit Before Low O After (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact Init.
Qed.

Lemma bal_warm_catalog {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b c ck head buf cell dir floor packet stop:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros M(N & Ix & LF & LH)Addr C E Before Low O After Init.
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
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t Ft).
exact(warm_after_catalog head en z ev a hp(ev+n2w 240)%w c rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
Before Low O After (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
Qed.
End Qz27b1.

Module Qz27b2.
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
Import Qz1cfc Qz221f Qz182c Qz184b Qz27b1 Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qzd52 Qz18 Qz1374 Qz2ac Qz31e Qz81 Qz1cfb Qz5 Qzc08 Qz1010 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruct_warm_catalog (head h x z:state 64 F) cell dir floor packet stop root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
w2n log<=floor ->w2n log<=w2n arr+128 ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros M B At Here En Run Low Ord Old.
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
exact(warm_address_catalog head y z ev a hp _ v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit) Before Low Ord ltac:(lia)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Old)).
Qed.
End Warm.
End Qz27b2.

Module Qz27b3.
Import Qz8e9 Qz927.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1cfc Qz229a Qz2617 Qz2618 Qz24c9 Qz25c3 Qz21ad Qz2244 Qz182c Qz22eb Qz182f Qz25cb Qz184b Qz1f39 Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz8b1 Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz1010 Qz1e Qz1631.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_getter_catalog input ctxt s0 k sys head cell dir floor packet stop (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->
log_packet_head o bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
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
intros Packet PL O BA Low SP Nib OriginHead Gx.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
destruct(destruct_common_rows o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold active_child;rewrite <-(f_equal (@globals 64 _) Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))as(ws & item & items & Placed & Gap & Seed & Prefix).
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rows & Cache).
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[LowKey|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first key I LowKey)|now left]. }
destruct(key_facts_of_lookup y bs tx key (proj2(proj2 I)) Mode)as(Kp & Kb).
exact(beacon_get_account input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia) O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I)))as(Tx & Bl).
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior & (rn & State) & Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qz27b3.

Module Qz27b4.
Import Qz8e9 Qz927.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz4f5 Qz1cfc Qz1c13 Qz1f12 Qz2617 Qz2618 Qz221f Qz1f38 Qz21ad Qz2128 Qz182c Qz184b Qz1f39 Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz184e Qz4a Qz8b1 Qz23 Qzd52 Qz12bc Qz18 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz1010 Qz1e Qz1631 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem alive_catalog input ctxt s0 k sys head cell dir floor packet stop (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
(exists ws item items,cache_placed o ws bs /\destruct_gap o bs pl bo tx log msg fence items item /\
floored_rows o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\
cache_prefix o ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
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
intros (ws & item & items & Placed & Gap & Seed & Prefix) PL O BA Low SP Nib OriginHead Init.
assert(Mid:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y).
{
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live
ws item items Placed Gap Seed Prefix)as(Rows & Cache).
exact(proj1(beacon_optional_joint input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first (n2w 0) address lo items target _
D M0 Sys At U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Init)
Rows PL Before After O BA Low SP Nib OriginHead Kp Kb eq_refl B ltac:(lia))). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y _ My);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem destruct_alive_catalog input ctxt s0 k sys head cell dir floor packet stop (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz81.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->
log_packet_head o bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq At Here En Run Old Packet PL O BA Low SP Nib OriginHead Init.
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
exact(alive_catalog input ctxt s0 k sys head cell dir floor packet stop y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) Run
(destruct_common_rows o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold active_child;rewrite <-(f_equal (@globals 64 _) Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))
PL O BA Low SP Nib OriginHead (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Init)).
Qed.
End Qz27b4.

Module Qz27b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz6a5 Qz159 Qz184 Qz670 Qz4a Qzd4.
Import Qz25d9 Qz184b Qz1321.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz670.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz8f2.
Import Qzc08 Qzd60.
Import Qzebc Qzd65.

Import Qz127e.
Import Qzef0 Qzed2 Qzeed.
Import Qz6aa.
Import Qzc0c.
Import Qz129a.
Import Qz1321 Qz670.
Import Qz16fc.
Import Qz1848 Qze99 Qze97 Qz10e4 Qz1844.
Lemma layout_replay {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
heap_ptr_at t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->
replay_extension s t bs tx msg.
Proof.
intros Lay Pt Grow D B K Reads;split.
- refine(clear_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Grow D B Reads _).
intros a [I|[I|[I|(r & b & len & In & Peer & Seg & C)]]];apply K;
[now left|right;now left|right;right;now left|right;right;right;exists r,b,len;auto].
- pose proof Lay as(_ & _ & _ & _ & _ & _ & Fit & Top & _).
pose proof(w2n_lt hp).
intros i I;unfold gas_cell;apply K;right;right;left;unfold contained_word.
destruct I as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz27b5.

Module Qz27b6.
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
Import Qz1ef9 Qz1c09 Qz2617 Qz2631 Qz2207 Qz21fc Qz2632 Qz249c Qz2630 Qz20b4 Qz21ad Qz256e Qz1f39 Qz8b7 Qzd4 Qz3 Qz17c Qz2b5 Qzde Qz1376 Qz8b1 Qzd52 Qz1321 Qz18 Qz2ac Qz81 Qz1828 Qz5 Qz670 Qz1e Qz159.
Import Qz4a Qz182c Qz183c Qz21fe Qz107e Qz1765 Qz129f Qz177b.
Import Qz27b5 Qz184b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Theorem emitter_catalog input ctxt s0 k head cell dir floor packet stop s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
pending_reservations s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension x t bs tx msg.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run PL BO (Pair & (Warm & Fields) & Early).
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)
as(ws & item & L & Placed & Gap & Seed & Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(transfer_log_frontier x t _ hp ret (or_introl eq_refl) Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(emitter_lookup_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After (proj1(proj1 Packet) ev E) (Pres (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))) Lay Cell Run). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;refine(emitter_older_word input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim ltac:(lia) _ Run).
refine(separated_vector_frame s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size SmallCap Heap.
pose proof(proj1(proj1 Packet) ev E l data cap Slot Data Size SmallCap Heap)as(Above & _);left;lia. }
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory x a)
by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(layout_replay x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt (proj1 Span) Dom Byte LK)].
split.
- refine(beacon_lookup_transfer x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_accounts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
+ intros [].
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_stor") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_accts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.
End Qz27b6.

Module Qz27b7.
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
Import Qz1cfc Qz2617 Qz2212 Qz2618 Qz2249 Qz24e2 Qz27b6 Qz182c Qz2217 Qz21ad Qz24d3 Qz22eb Qz182f Qz1f39 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e.
Import Qz27b5 Qz184b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_catalog input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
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
Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x -> beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension x z bs tx msg.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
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
refine((fun result=>conj(proj1 result)(replay_trans x y z bs tx msg (replay_frame x y bs tx msg eq_refl)(proj2 result)))
(emitter_catalog input ctxt initial k head cell dir floor packet stop s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb
D M0 (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ev Ex Packet Slot Header After Layout Good _
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) Call PL BO (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
intros _ owns Rt;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt))).
Qed.
End Qz27b7.

Module Qz27b8.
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
Import Qz1c09 Qz2617 Qz249c Qz21ab Qz20b4 Qz21ad Qz1f47 Qz1f39 Qz2151 Qz8b7 Qz1f4a Qz8b1 Qzd52 Qz1ba Qz1321 Qz1981 Qze97 Qz1828 Qzf0d Qz5 Qz670 Qz159.
Import Qzd4 Qz4a Qz182c Qz183c Qz107e Qz1765 Qz129f Qz177b Qz18.
Import Qz27b5 Qz184b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

(* A call summary names the writable parts of the old packet.
   Fresh heap allocations need no individual frame lemmas. *)
Theorem packet_write_catalog {F} head cell dir floor packet stop(start s x t:state 64 F) ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(X:word 64->N->Prop) cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
active_child s ev ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
Step x ->heap_ptr_at x cursor ->heap_ptr_at t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->packet_allocations s ev base len /\w2n msg+176<=w2n base /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->mapped x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension x t bs tx msg.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame Mx PL BO (Pair & (Warm & Fields) & Early).
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)
as(ws & item & L & Placed & Gap & Seed & Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(Hp & Align & Lim & BT & TF & FM & F4 & F5 & BG & TG & L1 & L2 & L3 & Gr & _).
assert(cursor=hp)by(unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs") ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts") ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(lookup_layout_below x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold contained_word in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_ & Above & owns & Rt & O).
destruct A as[A|J];[|unfold contained_word in J;lia].
destruct(reserved_lookup_apart x bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;apply Frame;[lia|intros b k Seg;destruct(Owned b k Seg)as(_ & Above & _);left;lia]. }
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory x a)
by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(layout_replay x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt (proj1 Span) Dom Byte LK)].
split.
- refine(beacon_lookup_transfer x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+ apply Keys;cbn;tauto.
+ intros [];apply Keys;cbn;tauto.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.
End Qz27b8.

Module Qz27b9.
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
Import Qz220a Qz224d Qz2615 Qz2617 Qz2212 Qz2618 Qz21ad Qz27b8 Qz182c Qz182f Qz1f39 Qz101e Qz2f2 Qzd4 Qz3 Qz2b5 Qz1369 Qz3e4 Qzde Qz1376 Qz8b1 Qzd52 Qz1b3d Qz18 Qz649 Qz2ac Qz3d2 Qz31e Qz81 Qz1981 Qz1377 Qz5 Qz64c Qz1010 Qz149 Qzd3 Qz159 Qz173.
Import Qz27b5 Qz184b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_call_catalog {F} head cell dir floor packet stop (start s h x t:state 64 F) pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>destruct_layout_step s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->preserves_reservations s x bs tx msg fence first ->Q x ->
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
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x -> beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension x t bs tx msg.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run PL BO Gx.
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
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(setter_keeps_frontier (w2n cursor)y t _ My (ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment y t _ My (ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine((fun result=>conj(proj1 result)(replay_trans x y t bs tx msg (replay_frame x y bs tx msg eq_refl)(proj2 result)))
(packet_write_catalog head cell dir floor packet stop start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb (relocated_segment s ev) cursor top
Es After Layout Packet (layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Py Pt Al (conj More Cap) D Byte _ _ _ My PL BO (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_accounts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_stor") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_accts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
- intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) base len Seg)as(Own & Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (Pres owns Rt))Own).
- intros a Low Clear.
exact(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
(ex_intro _ cursor(conj Py Low)) Clear).
Qed.
End Qz27b9.

Module Qz27ba.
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
Import Qz1cfc Qz27b9 Qz182c Qz224a Qz2617 Qz2212 Qz2249 Qz24e2 Qz2217 Qz181e Qz21ad Qz24d7 Qz24d3 Qz24d5 Qz22eb Qz182f Qz2585 Qz1f39 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz3e4 Qz44f Qz1a9 Qz1376 Qz8b1 Qz23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz1828 Qz5 Qz12ab Qz1010 Qz1e.
Import Qz27b5 Qz184b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_deletion_catalog input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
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
Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x -> beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension x z bs tx msg.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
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
exact(deletion_call_catalog head cell dir floor packet stop boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call PL BO Gx).
Qed.
End Qz27ba.

Module Qz27bb.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qz24dc Qzebc Qzeed.
Import Qz6aa Qzc0c Qz54 Qz8d5 Qzf19 Qz184.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.






Lemma block_mark_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall base off, (base=tx /\ (off=8 \/off=40)) \/ (base=msg /\ (off=152 \/off=160)) ->
gas_cell t base off=gas_cell s base off /\
forall h r,gas_cell s base off=Word(table_address r) ->truncate_row s h r ->truncate_row t h r.
Proof.
intros R M Run base off Peer.
pose proof R as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Bl & _).
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ os account_index_table Bl Mem)as(pre0 & item0 & post0 & _ & (Slot & _)).
destruct(returning_block_mark s t bs _ ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first Entry R)
as(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & Bs & Ts & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member en bs _ old account_index_table Block Mem)as(pre & item & post & Eo & ((_ & Cell) & _)).
unfold gas_cell in Cell;rewrite(f_equal (@memory _ _) Entry:memory en=memory s)in Cell.
pose proof(proj2 Slot)as Field;unfold gas_cell in Field;rewrite Field in Cell;injection Cell as Id.
unfold has_word in T;rewrite Id in T.
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group item It)as(Ready & Away).
pose proof(reusable_set_segment en fin hp item key (n2w 1) rv Ready H Lim Me T K V Body)as W.
assert(Keep:forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a).
{ intros b len a Own C;destruct(Bounds b len Own)as(L & Size & End).
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<- (f_equal (@memory _ _) Entry:memory en=memory s).
exact(W b len a L Size End (proj1(apart_as_segments _ _)Away b len Own)C). }
split.
- unfold gas_cell;destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
+ apply(Keep tx 72);[left;right;split;reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ apply(Keep tx 72);[left;right;split;reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- intros floor r S Tr.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(truncate_row_segments s t floor r Tr D B).
assert(Bind:gas_cell en base off=Word(table_address r)).
{ unfold gas_cell;rewrite(f_equal (@memory _ _) Entry:memory en=memory s);exact S. }
assert(Side:List.In r fresh \/List.In r warm).
{
(* Obtain membership on the selected side before using NoDup. *)
assert(Side:exists spec items,
(items=fresh \/items=warm) /\record_offset spec=off /\
exists specs,List.In spec specs /\List.Forall2(represents_block_row en base)specs items).
{ destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
- exists(Build_record_table 8 20 24 32),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[now left|exact Tx]]].
- exists(Build_record_table 40 52 56 8),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[cbn;auto 10|exact Tx]]].
- exists(Build_record_table 152 20 24 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[now left|exact Warm]]].
- exists(Build_record_table 160 52 56 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[right;now left|exact Warm]]]. }
destruct Side as(sp & items & Which & Off & specs & Member & Rows).
destruct(row_binding_member _ _ _ _ sp Rows Member)as(p & q & rest & E & ((_ & Read) & _)).
assert(I:List.In q fresh \/List.In q warm)by(destruct Which as[->| ->];[left|right];rewrite E;apply in_elt).
assert(Iq:List.In q((old++fresh)++warm))by(destruct I;apply in_or_app;[left;apply in_or_app;auto|auto]).
rewrite Off,Bind in Read;injection Read as Eq.
rewrite(reusable_address_unique en floor hp r q (proj1(truncate_row_frame s en _ _ Entry Tr)) (proj1(proj1 Group q Iq)) Eq);exact I. }
assert(Ir:List.In r((old++fresh)++warm))by(destruct Side;apply in_or_app;[left;apply in_or_app;auto|auto]).
assert(Ne:table_address item<>table_address r).
{ intro Same.
assert(Cut:(old++fresh)++warm=pre++item::(post++fresh++warm))by(rewrite Eo;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh++warm))(table_address item) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto. }
intros b len x Seg C.
destruct(proj1(proj1 Group r Ir))as(L & _ & St & Rep).
destruct(reusable_table_contents_segments en hp _ _ _ _ Rep L St b len Seg)as(Low & Size & End).
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<- (f_equal (@memory _ _) Entry:memory en=memory s).
exact(W b len x Low Size End (proj1(apart_as_segments _ _)(proj2 Group item r It Ir Ne)b len Seg)C).
Qed.
End Qz27bb.

Module Qz27bc.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qz24dc Qzebc Qzeed.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.





(* Journal writers update one transaction table. Its siblings need the
   original node words even if insertion relocates the destination. *)
Lemma other_mutation_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
forall base off,read_peer bs tx msg base off ->(off=8 \/off=40 ->record_offset sp<>off) ->
gas_cell t base off=gas_cell s base off /\
forall h r,gas_cell s base off=Word(table_address r) ->truncate_row s h r ->truncate_row t h r.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Sp Field M T Body.
destruct(row_binding_member _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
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

intros base off P Apart;split.
- unfold gas_cell;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+ apply(Owned bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(truncate_row_segments s t h r Tr D B).
pose proof(peer_location s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Ne:table_address item<>table_address r).
{ destruct Loc as[Old|[(Fresh & spec & Member & E & ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address rest0)(table_address item) Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ rewrite E;apply Apart;destruct P as[(Q & _)|[(_ & A)|(Q & _)]];try rewrite Q in *;lia. }
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
apply(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address(rest0++warm))(table_address item) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma nonread_mutation_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->record_offset sp<>8 ->record_offset sp<>40 ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
read_peers s t bs tx msg.
Proof.
intros R Sp Not8 Not40 Field M T Body base off Peer.
refine(other_mutation_peers s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp Field M T Body base off Peer _).
intros [->| ->];assumption.
Qed.

Lemma transient_mutation_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->record_offset sp=64 ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
read_peers s t bs tx msg.
Proof.
intros R _ Sp Off.
exact(nonread_mutation_peers s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp ltac:(lia) ltac:(lia)).
Qed.
End Qz27bc.

Module Qz27bd.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qzc0c Qz54 Qz6aa Qzebc Qzeed.
Import Qz24dc Qz24dd Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz27bb Qz24a5 Qz22ec.
Import Qz27ae.
Import Qz27bc Qz8c3 Qz1282 Qz1299 Qz185e Qzf19.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Lemma account_mark_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:
let RM:=fun x=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
pinned_reads origin s bs tx msg ->
(RM t /\pinned_reads origin t bs tx msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run (Reads & Pins).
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
pose proof R0 as(h0 & os & fs & ws & H0 & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx0 & _).
destruct(row_binding_member s tx tx_rows fs (Build_record_table 8 20 24 32) Tx0 (or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) TG Slot K Run)
as(en & fin & rv & Tab & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 8=Word(table_address item)).
{ change(gas_cell(state_frame en)tx 8=Word(table_address item));rewrite Entry;exact(proj2 Slot). }
pose proof(other_mutation_peers en fin bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) _ rv
(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first Entry R0) (or_introl eq_refl)
Cell Me Tab (or_introl(ex_intro _ addr(ex_intro _ (n2w 1)(conj Key(conj V Body))))))as Keep.
assert(P:forall base off,read_peer bs tx msg base off ->off<>8 ->
gas_cell t base off=gas_cell s base off /\
forall h r,gas_cell s base off=Word(table_address r) ->truncate_row s h r ->truncate_row t h r).
{ intros base off Kind N.
destruct(read_peers_frame s en bs tx msg Entry base off Kind)as(E & A).
destruct(Keep base off Kind ltac:(cbn[record_offset];intros;lia))as(B & C).
destruct(read_peers_frame fin t bs tx msg Exit base off Kind)as(D & F0).
split;[now rewrite D,B,E|].
intros h r Sl Tr;apply(F0 h r);[now rewrite B,E|apply(C h r);[now rewrite E|exact(A h r Sl Tr)]]. }
split.
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct Reads as
((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).

assert(Move:forall base off h r,read_peer bs tx msg base off ->off<>8 ->
gas_cell s base off=Word(table_address r) ->truncate_row s h r ->
gas_cell t base off=Word(table_address r) /\truncate_row t hp r).
{ intros base off h r Kind Ne Sl Tr.
destruct(P base off Kind Ne)as(E & Transfer).
pose proof(Transfer h r Sl Tr)as Post.
rewrite <-E in Sl.
pose proof(peer_location t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Sl Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Sl(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->linked_slot s msg off ->linked_slot t msg off).
{ intros off Km L stop Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(L h0 H0)as(r & Sl & Tr);exists r;exact(Move msg off h0 r (or_intror(or_intror(conj eq_refl Km))) ltac:(destruct Km;lia) Sl Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold read_peer;auto 7) ltac:(lia) (proj2 Sc) Rc)as(S & T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+ exact PostIndex.
+ destruct(Move bs 72 hb b ltac:(unfold read_peer;auto 6) ltac:(lia) (proj2 Sb) Rb)as(S & T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off (or_intror(or_intror(conj eq_refl I))) ltac:(destruct I;lia)));exact(Pins off I).
Qed.
End Qz27bd.

Module Qz27be.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qzc0c Qz54 Qz6aa Qzebc Qzeed.
Import Qz24dc Qz24dd Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz27bb Qz24a5 Qz22ec.
Import Qz27ae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Lemma block_mark_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
readable_block s bs addr ->mapped s ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros R0 R Ready M K Run (Reads & Pins).
pose proof(block_mark_peers s t bs pl rows n bo arr tx log builder msg fence first ret R0 M Run)as P.
split.
{ pose proof(readable_original_mark_index s t bs pl rows n bo arr tx log builder msg fence first addr ret R0 Ready M K Run)as PostIndex.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
pose proof R0 as(h0 & _ & _ & _ & H0 & _).
destruct Reads as
((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).

assert(Move:forall base off h r,((base=tx /\ (off=8 \/off=40)) \/ (base=msg /\ (off=152 \/off=160))) ->
gas_cell s base off=Word(table_address r) ->truncate_row s h r ->
gas_cell t base off=Word(table_address r) /\truncate_row t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E & Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite <-E in Slot.
pose proof(peer_location t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group (or_intror Kind) Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->linked_slot s msg off ->linked_slot t msg off).
{ intros off Km L stop Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(L h0 H0)as(r & Slot & Tr);exists r;exact(Move msg off h0 r (or_intror(conj eq_refl Km)) Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(auto 6) (proj2 Sc) Rc)as(S & T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+ destruct(Move tx 8 ha a ltac:(auto 6) (proj2 Sa) Ra)as(S & T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+ exact PostIndex.
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off (or_intror(conj eq_refl I))));exact(Pins off I).
Qed.
End Qz27be.

Module Qz27bf.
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
Import Qz8c3 Qz1c6 Qz2224 Qz8d7 Qz8b7 Qz1297 Qz1281 Qze1c Qzcdb Qz54.
Import Qz1c5b Qz217f Qz2223 Qz1f3a Qz129f Qz3 Qz1 Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qze3 Qze99 Qze97 Qz12ad Qz5 Qz1e.
Import Qz27bd Qz27be Qz27ae Qz24dd Qz1860 Qzed2 Qz22ec Qzf19.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>pinned_reads origin x bs tx msg).
Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t /\Pin t.

Lemma pinned_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(pinned_frame origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(pinned_frame origin s mark bs tx msg Entry Init)as Pm.
assert(Ready:readable_block mark bs key).
{ pose proof(proj1(proj2(proj1 Pm)))as Reads.
pose proof Tm as(hp & _ & _ & _ & H & Al & _).
destruct(block_read_target mark bs key hp H Al (account_block_key_frame_k s mark bs key Entry Phase))
as(tab & Slot & h & r & Ph & Addr0 & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(reusable_address_unique mark h h0 r r0 (proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
}
pose proof(block_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Tz Ready Mm Key Write Pm)as Pz.
destruct(Witness before done_ ret AtWitness (runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)
Read (pinned_frame origin marked before bs tx msg Next Pz))as(_ & End).
exact(pinned_frame origin done_ t bs tx msg Exit End).
Qed.

Lemma pinned_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_reads origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A & PhaseU).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(pinned_frame origin u t bs tx msg Same (proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM (pinned_frame origin u mark bs tx msg Entry (proj2 A)))as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(pinned_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read (proj2 C))as D.
exact(pinned_frame origin last t bs tx msg Exit D).
Qed.
End Account.

Theorem located_optional_reads origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(pinned_optional bs pl rows n bo arr tx log builder msg fence first origin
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
exact(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep)) Dom I).
Qed.
End Qz27bf.

Module Qz27c0.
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
Import Qz4f5 Qz27bf Qz27ae Qz24dc Qz225e Qz220e Qz3 Qz1 Qz44f Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qze3 Qz128a Qze97 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem alive_pinned_reads origin input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true en tx key ->account_block_key en bs key ->has_word en(strlit "addr")key ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
pinned_reads origin en bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Mid:relocation_step en y bs tx msg fence first).
{ refine(relocation_trans en x y bs tx msg fence first (relocation_frame en x _ _ _ _ _ eq_refl) _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(optional_relocation input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P B ltac:(lia) Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(account_block_key_frame_k en x bs key eq_refl Kb) eq_refl
(runtime_tables_data en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
intros Pins.
pose proof(proj1(Mid _ RM))as Ry.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(located_optional_reads origin input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P B ltac:(lia) Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(account_block_key_frame_k en x bs key eq_refl Kb) eq_refl
(runtime_tables_data en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)
(pinned_frame origin en x bs tx msg eq_refl Pins))as Py.
lazymatch goal with |- pinned_reads _ ?fin _ _ _ =>
exact(pinned_peers origin y fin bs pl rows n bo arr tx log builder msg fence first Ry
(runtime_tables_data y fin bs pl rows n bo arr tx log builder msg fence first Ry Data Dom Byte)
(read_peers_same y fin bs tx msg (f_equal fst Data) Dom Byte) Dom Py) end.
Qed.
End Qz27c0.

Module Qz27c1.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qzc0c Qz54 Qz6aa Qzebc Qzeed.
Import Qz24dc Qz24dd Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qzc06 Qz12cb Qz16b8 Qz66e Qz1321.
Import Qz27ae.
Import Qz1572 Qz25d0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma query_set_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->truncate_row s hp r ->
read_query hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros (H & Al & Lim & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Gr & _ & Bnd) IrG Tr RQ M T K V Run
(((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak) & Pins).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(G:=(old++fresh)++warm)in *.
destruct(query_owner_reloc s t r hp key value ret Tr H Al Lim RQ M T K V Run)as(stop & r' & Pt & At' & Span & Ea & Eb & Es & Tr' & ApT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Rq:forall q,List.In q G ->forall segbase k,instance_segments q segbase k ->88<=w2n segbase /\24<=k /\w2n segbase+k<=w2n hp).
{ intros q I segbase k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide segbase k Sg). }
assert(SF:forall segb len x,88<=w2n segb ->24<=len ->w2n segb+len<=w2n hp ->apart_from(fun segbase k=>segbase=segb /\k=len)r ->contained_word segb len x ->memory t x=memory s x).
{ intros segb len x B1 B2 B3 Ap C.
exact(reusable_set_segment s t hp r key value ret(proj1 Tr)H Lim M T K V Run segb len x B1 B2 B3(proj1(apart_as_segments _ _)Ap segb len(conj eq_refl eq_refl))C). }
assert(OwnK:forall segb len x,owns segb len ->contained_word segb len x ->memory t x=memory s x).
{ intros segb len x Ow C;destruct(Bnd segb len Ow)as(B1 & B2 & B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2(proj1 Gr r IrG)segb len c0 k0 Ow Sr). }
assert(RowK:forall q segb len x,List.In q G ->table_address q<>table_address r ->instance_segments q segb len ->contained_word segb len x ->memory t x=memory s x).
{ intros q segb len x Iq Nq Sg C;destruct(Rq q Iq segb len Sg)as(B1 & B2 & B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2 Gr r q IrG Iq(fun E0=>Nq(eq_sym E0))segb len c0 k0 Sg Sr). }
split.
2:{ intros off I;rewrite <-(Pins off I);unfold gas_cell;apply(OwnK fence(w2n first-w2n fence));[right;auto|].
unfold contained_word;destruct I as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall base off h q,read_peer bs tx msg base off ->
gas_cell s base off=Word(table_address q) ->truncate_row s h q ->
exists z,gas_cell t base off=Word(table_address z) /\truncate_row t stop z /\
table_address z=table_address q /\table_bytes z=table_bytes q).
{ intros base off h q Kind Slot Row.
assert(Cell:gas_cell t base off=gas_cell s base off).
{ unfold gas_cell;pose proof(w2n_lt hp);destruct Kind as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
- apply(OwnK bs 80);[left;left;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
pose proof(peer_location s bs tx msg old fresh warm base off h q hp _ Bl Tx W Gr Kind Slot Row)as Loc.
assert(Iq:List.In q G).
{ destruct Loc as[J|[(J & _)|J]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
destruct(classic(table_address q=table_address r))as[E|Ne].
- assert(q=r)by exact(reusable_address_unique s h hp q r (proj1 Row)(proj1 Tr)E).
subst q;exists r';rewrite Cell,Slot,Ea;auto.
- exists q;split;[now rewrite Cell|split;[|auto]].
apply(truncate_row_raise_bound t hp stop q);[|exact(proj1 Span)].
apply(truncate_row_segments s t hp q (conj (proj1(proj1 Gr q Iq))(proj2 Row)) Dom Byt).
intros x len y Seg C;exact(RowK q x len y Iq Ne Seg C). }
assert(Link:forall off,read_peer bs tx msg msg off ->linked_slot s msg off ->linked_slot t msg off).
{ intros off Kind L top Ptr;unfold heap_ptr_at in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as <-.
destruct(L hp H)as(z & Slot & R);destruct(Move msg off hp z Kind Slot R)as(q & S & P & _);exists q;auto. }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold read_peer;auto 6) (proj2 Sc) Rc)as(q & S & P & E & D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|split;[exact P|]]].
rewrite D,E;exact Wc.
- split.
+ destruct(Move tx 8 ha a ltac:(unfold read_peer;auto 6) (proj2 Sa) Ra)as(q & S & P & E & D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|split;[exact P|]]].
rewrite D;exact Wa.
+ destruct(Move bs 72 hb b ltac:(unfold read_peer;auto 6) (proj2 Sb) Rb)as(q & S & P & E & D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|split;[exact P|]]].
rewrite D;exact Wb.
- apply Link;[unfold read_peer;auto 6|exact Aa].
- apply Link;[unfold read_peer;auto 6|exact Ak].
Qed.

Lemma resident_set_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->truncate_row s hp r ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros Lay Member Tr Key.
exact(query_set_reads origin s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret
Lay Member Tr (or_intror Key)).
Qed.
End Qz27c1.

Module Qz27c2.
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
Import Qzd65 Qz1cfc Qz220e Qz182f Qz221d Qz1d0a Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qz18 Qz1374 Qz1c4d Qz54 Qz1659 Qz1cfb Qz5 Qzc08 Qz159 Qzebc Qz4f.
Import Qz24dc Qz27ae Qz27c1 Qze97 Qz1388.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.



Lemma destruct_warm_reads {F}(origin s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b rv:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros M(N & Ix & LF & LH)Addr E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(warm_address_event s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(pinned_frame origin s t bs tx msg Frame).
- intros Pins;apply(pinned_frame origin fin t bs tx msg End).
assert(Me:mapped entry)by(change(mapped(state_frame entry));rewrite Start;exact M).
assert(Pe:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Start;exact Hp).
assert(Slot:gas_cell entry msg 152=Word(table_address a))by(change(gas_cell(state_frame entry)msg 152=Word(table_address a));rewrite Start;exact S152).
pose proof(truncate_row_data s entry hp a (f_equal (@memory 64 _)Start)(f_equal (@memaddrs 64 _)Start)(f_equal (@be 64 _)Start) Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+table_bytes a<=dimword 64)by(now rewrite Bytes).
assert(Rt:runtime_message_tables entry bs pl rows n bo arr tx log builder msg fence first)
by(exact(rt_same s entry _ _ _ _ _ _ _ _ _ _ _ _ RM (f_equal (@memory 64 _)Start)(f_equal (@globals 64 _)Start)(f_equal (@memaddrs 64 _)Start)(f_equal (@be 64 _)Start))).
destruct Rt as(h & u & v & w & L).
pose proof L as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Gr & _).
unfold heap_ptr_at in Pe,H;rewrite Pe in H;injection H as <-.
refine(query_set_reads origin entry fin bs pl rows n bo arr tx log builder msg fence first hp u v w a _ _ ret L _ Re
(or_introl(conj Hi Width)) Me T K V SetCall (pinned_frame origin s entry bs tx msg Start Pins)).
destruct(peer_location entry bs tx msg u v w msg 152 hp a hp _ Bl Tx W Gr
(or_intror(or_intror(conj eq_refl(or_introl eq_refl)))) Slot Re)as[I|[(I & _)|I]];
apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
Qed.
End Qz27c2.

Module Qz27c3.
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

Theorem resident_optional_reads origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (fun x=>pinned_reads origin x bs tx msg) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(pinned_frame origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _).
pose proof Kx as(_ & item & _ & Slot & _).
destruct(returning_mark_read x y 8 "addr" tx (table_address item)addr (proj1 Mx) TG Slot A Mark)
as(en & fin & ret0 & Tab & Key & V & Entry & Body & Exit).
destruct(runtime_msg_state_frame x en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp & old & fresh & warm & Lay).
destruct(table_resident_key_frame x en tx 8 20 addr Entry Kx)as(h & q & H & Sq & Tr & Wq & Q).
pose proof Lay as(Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Wa & Gr & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
pose proof(proj2 Sq)as Fld;change(gas_cell(state_frame en)tx 8=Word(table_address q))in Fld.
rewrite Entry in Fld;change(gas_cell x tx 8=Word(table_address q))in Fld.
rewrite(proj2 Slot)in Fld;injection Fld as Same;rewrite Same in Tab.
apply(pinned_frame origin fin y bs tx msg Exit).
refine(resident_set_reads origin en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm q addr (n2w 1) ret0
Lay _ Tr Q _ Tab Key V Body (pinned_frame origin x en bs tx msg Entry I)).
+ pose proof(peer_location en bs tx msg old fresh warm tx 8 hp q hp _ Bl Tx Wa Gr
(or_intror(or_introl(conj eq_refl(or_introl eq_refl)))) (proj2 Sq) Tr)as L.
destruct L as[L|[(L & _)|L]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
+ change(mapped(state_frame en));now rewrite Entry.
- intros x y addr v R T Mx (hp & q & H & Sq & Tr & Wq & Q) A Mark I.
refine(block_mark_reads origin x y bs pl rows n bo arr tx log builder msg fence first addr v R T _ Mx A Mark I).
exists hp,q;exact(conj H(conj Sq(conj Tr(conj Wq(or_intror Q))))).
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
exact(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep)) Dom I).
Qed.
End Qz27c3.

Module Qz27c4.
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
Import Qz1c5b Qz229a Qz27bf Qz2244 Qz24dd Qz27ae Qz22eb Qz225e Qz220e Qz24cc Qz27c3 Qz3 Qz1 Qz44f Qz12bc Qz186f Qz5d5 Qz81 Qze3 Qze99 Qze97 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem getter_pinned_reads (origin:S) input ctxt initial k (s t:S) key lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot getter s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")key ->readable_key bs tx msg fence first s key ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
pinned_reads origin s bs tx msg ->Tables t /\pinned_reads origin t bs tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time Pins.
set(R:=fun u:S=>Tables u /\pinned_reads origin u bs tx msg).
refine(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I Pins) _ _ _ _ Call).
- intros u w Frame (L & Read).
exact(conj(proj1(peers_frame bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(pinned_frame origin u w bs tx msg Frame Read)).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Read) F.
pose proof(runtime_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
split;[exact Post|].
exact(pinned_peers origin u w bs pl rows n bo arr tx log builder msg fence first Live Post
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first u w hp Live Post Before Dom Byte
(fun a _=>Keep a))) Dom Read).
- intros en last rv At Fr Ad (L & Read) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(proj1 Read)as(Cache & Ix & _).
destruct Key as[Key|Created].
+ assert(Mode:lookup_key en bs tx key).
{ destruct Key as[Low|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first key
(conj L(conj Cache Ix)) Low)|now left]. }
destruct(key_facts_of_lookup en bs tx key Ix Mode)as(Tx & Bl).
split.
* exact(proj1(optional_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L _ L)).
* exact(located_optional_reads origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L Read).
+ destruct(created_key_reads en bs tx msg fence first key
(created_key_keep s en _ _ _ _ _ _ (fun X V=>proj1(relocation_frame s en bs tx msg fence first Fr X V)) Created)
Ix)as(Tx & Bl).
split.
* exact(proj1(resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L _ L)).
* exact(resident_optional_reads origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L Read).
Qed.
End Qz27c4.

Module Qz27c5.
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
Import extra.
Import alignment.
Import Ast HostMemory.
Import Qz1c5b Qz1cfc Qz27c0 Qz221f Qz24c5 Qz24c9 Qz27c2 Qz27c4 Qz27ae Qz22eb Qz182f Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz4a Qz12bc Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz1010 Qz1e Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Section WarmRead.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Lemma destruct_warm_pin origin (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->pinned_reads origin x bs tx msg ->pinned_reads origin z bs tx msg.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(destruct_warm_reads origin y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Run (pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
End WarmRead.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem destruct_alive_pin origin input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz81.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->pinned_reads origin x bs tx msg ->pinned_reads origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B At Here En Run Bound Old.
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
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup y bs tx (ev+n2w 240)%w (proj2(proj2 I))(or_introl(conj Hi Fit)))as(Tx & Bl).
exact(alive_pinned_reads origin input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) U P Run Bound Sponge _
Tx Bl eq_refl (proj1 I) (pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
Theorem destruct_getter_pin origin input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->pinned_reads origin x bs tx msg ->pinned_reads origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B Eq Loc Order At Here En Run Bound Old.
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
exact(proj2(getter_pinned_reads origin input ctxt s0 k y z key lower bs pl rows n bo arr tx log builder msg fence first v
D (reached_trans _ _ _ _ _ _ Sys Path) U P (proj1 I) A
(readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) Key)
Sponge Run Bound (pinned_frame origin x y bs tx msg eq_refl Old))).
Qed.
End Qz27c5.

Module Qz27c6.
Import Qz8e9 Qz927.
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
Import Qz27b0 Qz27b2 Qz27b3 Qz27b4 Qz182c Qz1631.
Import Qz27b7 Qz27ba.
Import Qz27c5 Qz184b Qz27ae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Context (head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Definition destruct_move_site sys lower:Prop:=
forall h site args x body ls rt v z,
reached (function_body guestFn_process_unchecked_system_transaction)sys opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site (strlit "move_ether") args ->G x ->Step x ->
Qz81.entry_call x (strlit "move_ether") args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->G z /\replay_extension x z bs tx msg.

Theorem destruct_catalog_preserved input ctxt s0 k sys t lower root stack ev rec tail l a b:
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
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G s ->destruct_move_site sys lower ->G t /\replay_extension s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run PL O BA Low SP Nib OriginHead FP FB Gs Mut.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(destruct_catalog_flow s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After head cell dir floor packet stop main sys t lower ev rec
M (proj1 St) Site Fetch Fr Gap (executing_stack_floor s ev rec St) Time _ _ Gs Run).
2:{ intros x Old.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet (proj1(proj1 St)))
as(ws & item & items & Placed & Gap0 & Seed & Prefix).
destruct(Old ws item items Placed Gap0 Seed Prefix)as(_ & _ & _ & _ & hp & o & f & w & Lay & _).
exists hp,o,f,w;exact Lay. }
intros h site f args x body ls rt v z Hit Eq Name At Here (Gx & Old) En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
assert(Post:G z /\replay_extension x z bs tx msg).
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- split.
2:{ intros R;exact(destruct_warm_pin s bs pl rows n bo arr tx log buf msg fence first x h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call (conj R(fun _ _=>eq_refl))). }
exact(destruct_warm_catalog s bs pl rows n bo arr tx log buf msg fence first Before After head h x z cell dir floor packet stop
root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low ltac:(lia) Gx).
- split.
2:{ intros R;exact(destruct_alive_pin x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh At Here En Call Bound
(conj R(fun _ _=>eq_refl))). }
exact(destruct_alive_catalog input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq At Here En Call Old Packet PL O BA Low SP Nib OriginHead Gx).
- split.
2:{ intros R;exact(destruct_getter_pin x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh Eq Loc Order At Here En Call Bound
(conj R(fun _ _=>eq_refl))). }
exact(destruct_getter_catalog input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old Packet PL O BA Low SP Nib OriginHead Gx).
- exact(Mut h site args x body ls rt v z Hit Eq At Here Gx Old En Call Bound).
- exact(destruct_emit_catalog input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx).
- exact(destruct_deletion_catalog input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx). }
split;[split;[exact(proj1 Post)|]|exact(proj2 Post)].
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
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
Qed.
End Sites.
End Qz27c6.

Module Qz27c7.
Import Qz8e9 Qz927.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qzd65 Qz1f0b Qz1c13 Qz229a Qz2180 Qz22eb Qz25ee Qz25ef Qz6aa Qz8b7 Qz3 Qz1 Qz44f Qz184e Qz23 Qzd52 Qz12bc Qz184 Qz18 Qzc0c Qz5d5 Qzd5d Qz81 Qz11c8 Qz129a Qzed2 Qze3 Qz1293 Qze97 Qz5 Qz12ab Qzc08 Qz1e Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc.
Import Qz262b Qz182c Qz25c3 Qz25cb Qz1631.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Theorem transfer_getter_catalog input ctxt s0 k head cell dir floor packet stop sys y z v lower bs pl rows n bo arr tx log buf address msg fence first lo items key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)y ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables y bs pl rows n bo arr tx log builder msg fence first ->
has_word y(strlit "addr")key ->readable_key bs tx msg fence first y key ->
R y ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder R Sys Path U P Run Bound Sponge Before After (Tables & Ix & _) A Key Rows PL O BA Low SP Nib OriginHead Gy.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key (conj Tables Ix) Small)|now left]. }
destruct(key_facts_of_lookup y bs tx key Ix Mode)as(Kp & Kb).
exact(beacon_get_account input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia) O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(created_key_reads y bs tx msg fence first key New Ix)as(Tx & Bl).
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior & (rn & State) & Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qz27c7.

Module Qz27c8.
Import Qz8e9 Qz927.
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
Import Qz55 Qz8b1 Qz182c Qz27c7 Qz27b8 Qz21ad Qz184b Qz1631 Qz107e Qzd4.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import Qz184b Qz24dc Qz27ae Qz24dd Qz27c4 Qze99 Qze97 Qz54.

Lemma replay_from_peers {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first ->
read_peers x y bs tx msg ->memaddrs y=memaddrs x ->replay_extension x y bs tx msg.
Proof.
intros Rx Ry Peers D R.
exact(pinned_peers x x y bs pl rows n bo arr tx log builder msg fence first Rx Ry Peers D (conj R(fun _ _=>eq_refl))).
Qed.

Theorem transfer_catalog head cell dir floor packet stop ev input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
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
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
active_child origin ev ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G en ->
(forall u last rv key,reached move en (function_body guestFn_modify_state_commit)u ->
Step u ->R u ->G u ->has_word u(strlit "addr")key ->readable_key bs tx msg fence first u key ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return rv),last) ->G last /\replay_extension u last bs tx msg) ->
G fin /\replay_extension en fin bs tx msg.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap G Ev Packet PL O BA LowFloor SP Nib OriginHead FP FB Ge Commit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(Q:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->
memaddrs y=memaddrs x ->be y=be x ->G y).
assert(LiftG:forall x,mapped x ->G x ->Q x).
{ intros x Mx Gx y Same Dom Byte.
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte _ _ _ Gx).
- intros;now rewrite(f_equal snd Same:globals y=globals x).
- now rewrite(f_equal snd Same:globals y=globals x).
- intros;now rewrite(f_equal fst Same:memory y=memory x). }
set(P:=fun x=>replay_extension en x bs tx msg /\ Q x /\ Step x /\ R x /\ transfer_step en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qz1c13.cache_prefix origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qz11c8.witness_cache_after_workspaces start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin ->G fin /\replay_extension en fin bs tx msg)by(intros (E & Qf & _);exact(conj(Qf fin eq_refl eq_refl eq_refl)E)).
apply Done.
apply(transfer_heap_keys en fin P value M (conj (replay_frame en en bs tx msg eq_refl)(conj (LiftG _ M Ge)(conj Initial(conj Live (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl))))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Replay & Qx & Old & Tables & Word);split.
{ refine(replay_trans en x y bs tx msg Replay _).
exact(replay_from_peers x y bs pl rows n bo arr tx log builder msg fence first (proj1 Tables)
(proj1(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables))
(read_peers_same x y bs tx msg (f_equal fst Same) Domain Byte) Domain). }
split.
{ intros z A B C;exact(Qx z (eq_trans A Same)(eq_trans B Domain)(eq_trans C Byte)). }
split.
{ apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(transfer_trans en x y bs tx msg fence first Word (transfer_data x y bs tx msg fence first Same Domain Byte)).
- intros x (_ & _ & _ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My (Replay & Qx & Old & (Tables & Idx & Floor & Links) & Word) Frame Upper Keys;split.
{ pose proof(runtime_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Frame)as Post.
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(replay_trans en x y bs tx msg Replay
(replay_from_peers x y bs pl rows n bo arr tx log builder msg fence first Tables Post
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Tables Post Ptr Dom Byte
(fun a _=>Below a))) Dom)). }
split.
{ apply(LiftG _ My).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
refine(proj1(packet_write_catalog head cell dir floor packet stop start origin x y ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(fun _ _=>False) hp top Ev After Layout Packet Old Ptr Pt Al Span Dom Byte _ _ _ Mx FP FB (Qx x eq_refl eq_refl eq_refl))).
- intros name Hit;apply Keys;destruct Hit as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros b len Bad;contradiction.
- intros a Small _;exact(Below a Small). }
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
- intros site args Here x body ls rt r y At (Replay & Qx & Old & Tables & Word) Enter Run Flow.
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
{ refine(replay_trans en x y bs tx msg Replay _).
intros Rx.
exact(proj2(getter_pinned_reads x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved (proj1 Tz) Addr Safe Sponge Run Time
(pinned_frame x x z bs tx msg eq_refl (conj Rx(fun _ _=>eq_refl))))). }
split.
{ pose proof(path_mapped _ _ _ _ Map Visit)as Mz.
apply(LiftG _ (mapped_preserved _ _ _ _ Run Mz)).
destruct(destruct_common_rows origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Ev)
as(ws & item & items & Placed & Gap & Seed & Prefix).
exact(transfer_getter_catalog input ctxt initial k head cell dir floor packet stop sys z y v lower bs pl rows n bo arr tx log buf address msg fence first lo items key
D Sys (reached_trans _ _ _ _ _ _ FromSys Seen) Releases Saved Run Time Sponge Before After Tz Addr Safe
(proj1(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item items Placed Gap Seed Prefix)) PL O BA LowFloor SP Nib OriginHead (Qx z eq_refl eq_refl eq_refl)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(transfer_getter_layout input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys (reached_trans _ _ _ _ _ _ FromSys Seen) Releases Saved Run Time (Work ws item Prefix) Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(transfer_trans en x y bs tx msg fence first Word
(transfer_trans x z y bs tx msg fence first (transfer_data x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen (Replay & Qu & Old & Ready & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K)]. }
destruct(readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
assert(Addr:exists key,has_word u(strlit "addr")key /\readable_key bs tx msg fence first u key).
{ destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)]. }
destruct Addr as(key & A & Read).
pose proof(path_mapped _ _ _ _ M Seen)as Mu.
destruct(Commit u last rv key Seen Old Ready (Qu u eq_refl eq_refl eq_refl) A Read Run)as(Gl & Repl).
split;[exact(replay_trans en u last bs tx msg Replay Repl)|].
split.
{ exact(LiftG _ (mapped_preserved _ _ _ _ Run Mu) Gl). }
split.
{ pose proof(transfer_table_bindings_at_reached en u move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run). }
exact(conj New(transfer_trans en u last bs tx msg fence first Word Upper)).
Qed.
End Qz27c8.

Module Qz27c9.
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
Import Qzd4 Qz1736 Qz25b5 Qz182c Qz25b6 Qz25bc Qz252d Qz3 Qz1 Qz44f Qzde Qz1ebf Qzd52 Qz41a Qz18 Qzdf7 Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz1631.
Import Qz25bd Qz25ce Qz21de Qz182f.
Import Qz252e.
Import Qz229a.
Import Qz25d2 Qz25da Qz25dd Qz2ac Qz25d8.
Import Qz184b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem transfer_commit_replay input ctxt s0 k head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_modify_state_commit)en ->
G en ->Live en ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key en bs tx msg fence first key) ->
has_word en(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return rv),fin) ->G fin /\replay_extension en fin bs tx msg.
Proof.
intros D start G Live Map Site Ge Le PL Before After Output Array Floor Order Sep Ke Run.
pose proof(path_mapped _ _ _ _ Map Site)as Me.
refine((fun result=>conj (proj1(proj1 result))(proj2(proj2(proj2(proj2(proj2(proj1 result))))))) (commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) en fin key rv Me Ge Le Ke Run _ _)).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right;exact(created_key_keep en x bs tx msg fence first key ToJournal K0)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V Here Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V Here Eval)as(Safe & Replay & Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
refine(clear_effects input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Mx (reached_trans _ _ _ _ _ _ Site Hit) Gx Lx PL Before After ltac:(lia) Array ltac:(lia) Order Eval _ _).
+ intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
+ intros a b r tab q Visit _ Ga La Sl T K Ev.
exact(clear_delete start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
Map Ga La PL Before After Output Array Floor Sl T K Visit Ev).
Qed.
End Qz27c9.

Module Qz27ca.
Import Qz8e9 Qz927.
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
Import Qz1e51 Qz1cfc Qz2616 Qz2618 Qz24c5 Qz2253 Qz24cb Qz22eb Qz182f Qz1f39 Qz27c8 Qz27c9 Qz182c Qz21ad Qz8b1 Qz1631 Qz105f Qz10d5 Qzd54 Qz8b7 Qz3 Qz17c Qz1 Qz450 Qz44f Qz1a9 Qz32a Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz18 Qzdf7 Qz2ac Qz5d5 Qz8eb Qze1 Qz31e Qz1d56 Qz81 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz8f2 Qz6ac.
Import Qz2617.
Import Qz184b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_packet_catalog input ctxt s0 k head cell dir floor packet stop ev sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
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
Step en ->active_child origin ev ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension en t bs tx msg.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Ev Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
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
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & limit & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(transfer_catalog head cell dir floor packet stop ev input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0
Ev Packet PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead FP FB Ge _).
intros u last rv key Seen Su Ready Gu A Read Run.
destruct(destruct_common_rows origin block pl rows n bo arr tx j buf address msg fence first lo start ev kb Layout Packet Ev)
as(ws & item & items & Placed & Gap & Seed & Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior & (rn & State) & Fl) & _).
refine(transfer_commit_replay input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop msg fence first address key rv
D M (reached_trans _ _ _ _ _ _ Pro Seen) Gu _ PL Before BeforeTx Out BA Low Order Read A Run).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.

Theorem destruct_move_catalog input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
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
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension x z bs tx msg.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Packet L0 PL Out BA Low SP Nib OriginHead FP FB Gx.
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
destruct(move_packet_catalog input ctxt initial k head cell dir floor packet stop ev start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Layout U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
(proj1(proj1(proj1(proj2(proj2 B))))) Packet L0 PL Out BA Low SP Nib OriginHead FP FB
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))as(Gz & E).
exact(conj Gz(replay_trans x y z bs tx msg (replay_frame x y bs tx msg eq_refl) E)).
Qed.
End Qz27ca.

Module Qz27cb.
Import Qze2e.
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
Import Qz1c09 Qz20b0 Qz2617 Qz2638 Qz20fe Qz1f38 Qz181e Qz21ab Qz21ad Qz20f8 Qz2515 Qz1f39 Qz8b7 Qz3 Qz44f Qz1a9 Qz8b1 Qz1aac Qzd52 Qz133e Qz18 Qz1da Qz5d5 Qz81 Qze3 Qz5 Qz1e.
Import Qz27ac Qz27a6.
Import Qz27c6 Qz27ca Qz182c Qz1f3a Qz1631.
Import Qz20fa Qz269b.
Import Qz184b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem destruct_catalog_replay cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension s t bs tx msg.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

intros L0 PL Out BA Low SP Nib FP FB Gs.
destruct Read as(Loc & Marks & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(B:Qz1cfc.bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj (conj X(conj C(fun _ _=>eq_refl)))(conj (conj (proj1(proj1 X)) L)Ix))). }
refine(destruct_catalog_preserved s bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
B (Loc ev E) Order Fetch Call PL ltac:(lia) BA ltac:(lia) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Root Path) FP FB Gs _).
intros h site args x body ls rt v z Hit Eq A Here Gx Old En Run Bound.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
exact(destruct_move_catalog input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Root U P Before After (Qz2ac.path_mapped _ _ _ _ M Root) Site Fetch B (Loc ev E) Order Floor Time
Init Journal Hit Eq A Here En Run Bound Old Good L0 PL Out BA Low SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Root Path) FP FB Gx).
Qed.

Theorem destruct_catalog_closed cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout
L0 PL Out BA Low SP Nib FP FB Gs.
exact(proj1(destruct_catalog_replay cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)).
Qed.
End Qz27cb.

Module Qz27cc.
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
Import Qz5 Qzde Qzf0c Qz133e Qz127b Qze93.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qze97 Qz1848 Qzef6 Qzd4 Qz1343 Qz1765 Qz6f5 Qzed2 Qz159 Qzd65 Qzc08 Qz12cd.
Import Qz2064.
Lemma reads_to_head {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order s msg ->beacon_reads s bs tx msg ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->child_message_links s child msg ->
read_head bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order (Cache & Idx & Aa & Ak) Fr Low Gap St Links.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & W & Group & _).
pose proof Order as(OL & OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].

unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & Wa & _);change(gas_cell s msg 152=Word(table_address a))in WordA.
destruct BindB as((_ & WordB) & Wb & _);change(gas_cell s msg 160=Word(table_address b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' & Sa & Ta);destruct(Ak hp H)as(b' & Sb & Tb).
assert(a'=a)by(apply(reusable_address_unique s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(reusable_address_unique s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:load_table(memory s)msg 152=table_address a)by(change(theWord(gas_cell s msg 152)=table_address a);now rewrite WordA).
assert(B:load_table(memory s)msg 160=table_address b)by(change(theWord(gas_cell s msg 160)=table_address b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L & _);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia))
(conj(older_instance_apart_child s hp a child RA Floor)(older_instance_apart_child s hp b child RB Floor))))))).
Qed.
End Qz27cc.

Module Qz27cd.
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
Import Qz1cfc Qz27cb Qz181e Qz20fa Qz21ad Qz1f11 Qz182c Qz200d Qz2064 Qz2587 Qz2515 Qz27cc Qz1f39 Qz8b7 Qzf0c Qzd4 Qz3 Qz44f Qz1a9 Qz4a Qz8b1 Qz1aac Qzd52 Qz133e Qz18 Qz1da Qz2ac Qz5d5 Qze93 Qz81 Qz6f5 Qze3 Qz5 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem destruct_head_reads cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
(exists ev rec,startup_stack t ev rec) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

intros L0 PL Out BA Low SP Nib FP FB Gs (ev2 & rec2 & Stack).
destruct(destruct_catalog_replay cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)as(Gt & Replay).
destruct(Replay(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Post & Pins).
destruct Read as(Loc & Marks & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(B:Qz1cfc.bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj (conj X(conj C(fun _ _=>eq_refl)))(conj (conj (proj1(proj1 X)) L)Ix))). }

destruct(readable_destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P (path_mapped _ _ _ _ M Root) Site Fetch B (Loc ev E) Order Floor Time Layout Orders Marks (proj1(proj1 Good)ev E) Call)
as(_ & Et & Rt & Saved).
pose proof Stack as(Et' & Rt' & _).
unfold active_child in Et,Et';rewrite Et in Et';injection Et' as <-.
rewrite Rt in Rt';injection Rt' as <-.
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt))) Post Fr Lo Sep Stack _).
assert(Cells:forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;apply Saved;split.
- right;destruct I as[->| ->];auto.
- pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
unfold child_message_links,load_table;unfold gas_cell in Pins,Cells.
rewrite (Cells 168 (or_introl eq_refl)),(Cells 176 (or_intror eq_refl)),
(Pins 152 (or_introl eq_refl)),(Pins 160 (or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qz27cd.

Module Qz27ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze6b Qz1bf1 Qze68 Qzd4 Qz3 Qz1 Qze05 Qz4a Qzde Qz8b1 Qz473 Qz477 Qz18 Qz2c Qze6a Qz81 Qz54 Qz5.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Theorem selfbalance_body_local {F} root (start s t:state 64 F) ev msg target r
(P:state 64 F->Prop):
reached root start (function_body guestFn_op_selfbalance) s ->mapped s ->frame_record ev ->
(w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->gas_cell s ev 112=Word msg ->gas_cell s msg 32=Word target ->
(forall x,P x ->active_child x ev) ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall stmt x y o fuel,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->launch_flow o ->P y) ->
(forall mid en z v,evaluate(balance_fee,s)=(None,mid) ->state_frame en=state_frame mid ->reached root start (function_body guestFn_get_account) en ->
has_word en (strlit "addr") target ->P en ->
evaluate(function_body guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(function_body guestFn_op_selfbalance,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good || contradiction. }
pose proof(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:gas_cell mid ev 112=Word msg).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid msg 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite (frame_slot_offset ev j) in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:Qz81.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Getter mid en z v Fee eq_refl GetAt eq_refl (Frame mid en eq_refl Lmid) Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as <- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl (mapped_preserved _ _ _ _ Body Mm) (Frame z last eq_refl Lz) Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.
End Qz27ce.

Module Qz27cf.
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
Import Qz1bf1 Qz1efd Qz21bc Qz21be Qz229a Qz2244 Qz2558 Qz252f Qz27ce Qzd4 Qz3 Qz1c1f Qz44f Qz4a Qz23 Qz1305 Qz1ebf Qz12bc Qz473 Qz1b51 Qzf21 Qzf26 Qz18 Qz177b Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qze3 Qz5 Qz1cf9 Qz1e Qz1577 Qz129f.
Import Qz55 Qz12d2 Qz1c5a Qz127b Qz12c1 Qz1c5b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Theorem resident_self_reads input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
transaction_fields_after_record h tx ->
(separated_block_account_key bs target \/created_key h bs tx msg fence first target) ->
let P:=fun s=>placed_frame_buffer s ev /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target Fields TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_local body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Buf & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)F)Buf)|].
refine(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
_)).
exists a,b;exact(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))).
- intros stmt x y o fuel Check Mx (Buf & J & Ix & a & b & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(buffered_phrase stmt x y ev rec fuel o Check Mx Fr (conj St Buf) Call Flow))|].
refine(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
_)).
exists a,b;exact(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)).
- intros mid en z v Fee Eq Site Key (Buf & J & Ix & a & b & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Keep:(forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q) ->placed_frame_buffer z ev).
{ intro High;apply(buffer_fields_transfer en z ev).
- exact(get_account_frame_keys en z _ (proj1(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Visit))) Get _ (or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold gas_cell;unfold buffer_offset in I.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact Buf. }
destruct TK as[Sep|TK].
{ assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split.
{ apply Keep;intros q Hi Top.
exact(get_account_high_k input ctxt s0 k en z v q sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) (proj1 L) _ Kp Key Sp Top Hi U V Get (N.le_trans _ _ _ Time T)). }
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ destruct(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get)as(Iz & Lz).
split;[exact Iz|exists a,b;exact Lz]. }

destruct Live as(_ & J0 & Ix0 & _).
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame h en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory en=memory mid).
apply(proj2(proj2(stack_phrase_catalog_footprint balance_fee h mid ev rec 2%nat None eq_refl
Ms Fr (proj1(proj1(proj1 J0))) Fee Logic.I))).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:preserves_regions h en bs tx msg fence first).
{ apply(regions_frame h mid en _ _ _ _ _ Eq).
apply(regions_stack balance_fee h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr (proj1(proj1(proj1 J0))) Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(created_key_regions h en bs tx msg fence first target Rec TK)as KeyE.
destruct(created_key_reads en bs tx msg fence first target KeyE (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_setter_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia) Get)
as(Iz & LinkedZ & _ & Protected & Pass & Marks & Words).
pose proof(protected_chain en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
exact(conj (Keep(proj1(Protected sp Sp))) (conj Jz(conj Iz LinkedZ))).
Qed.
End Qz27cf.

Module Qz27d0.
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
Import Qz20fa Qz2064 Qz2515 Qz27cf Qz20ba Qz8b7 Qzd4 Qz3 Qz1c1f Qz450 Qz44f Qz1a9 Qz8b1 Qz23 Qz1b51 Qz18 Qz1da Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz129f.
Import Qz127b Qz54.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Import Ast HostMemory.


Theorem self_read_site input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
transaction_fields_after_record s tx ->readable_launcher bs tx msg fence first s ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->
read_head bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder Sys Path Hit U V Time Floor Order Fields Read Fund (Ix & e & r0 & a & b & _ & Lo & _ & ((E & R & _) & L)) Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M (Qz450.declaration_base guestAst _ s0 D) U V Sys Path Hit Time Fund)
as(_ & _ & root & stack & ev & rec & tail & l & N & X & C & Buf).
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof St as(Ev & Cur & _).
unfold active_child in E,Ev;rewrite Ev in E;injection E as <-.
rewrite Cur in R;injection R as <-.
refine(simple_dispatch_reads main sys s t 71 ev rec bs pl rows n bo arr tx log builder msg fence first a b
(or_introl eq_refl) At Fetch Ms Fr Lo Gap (conj(conj St Ix)(conj St L)) _ Call).
intros h y r Site Eq ((_ & Ih) & _ & Lh) Run Good.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(Xh & Rh & _).
destruct(proj1(readable_same bs tx msg fence first s h Eq Read)ev (proj1(proj1(proj1 Xh))))
as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 Lh)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fh:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros spec I;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s). }
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
destruct(resident_self_reads input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target
D Sys Site U V Time Floor Order N Lim Ptr Tgt Fh TK
(conj Bh (conj(conj Xh(conj Rh(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh))))) Run Good)as(_ & Jy & Iy & aa & ak & Ly).
pose proof(proj1(proj1(proj1 Jy)))as Sy;split;[exact(conj Sy Iy)|exists aa,ak;exact(conj Sy Ly)].
Qed.
End Qz27d0.

Module Qz27d1.
Import Qzf64 Qz2084 Qz205d Qz184e Qz200f Qz4a Qz1b65 Qz1375.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz2083 Qz205f Qz205b Qz2064 Qz1f4d Qz8b7 Qz1c1f Qz1893 Qz188f Qz188a Qz189f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz127b Qz23 Qz189a Qz1b51 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz1b42 Qz1afa Qz81 Qz54 Qz55 Qz1be6 Qz1981 Qze3 Qz5 Qz1e Qzc Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.



Lemma read_packet_owned {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
read_head bs pl rows n bo arr tx log builder msg fence first s ->
packet_prefix_owned s bs tx msg fence first.
Proof.
intros(((Tables & _) & _) & _).
exists(message_table_regions bs pl rows n bo arr tx log builder fence first).
split;[exact Tables|];split;left;left.
- right;right;right;right;right;split;reflexivity.
- right;right;right;left;left;left;split;reflexivity.
Qed.

Lemma shrinking_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
(forall root stack ev rec tail l u,
current_chain (dec_clock x) ev rec tail ->
reached Qz1e.entry_call start frame_dispatch_call en ->
nested_frames root stack ((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->placed_frame_buffer en ev ->
evaluate(frame_dispatch_call,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\placed_frame_buffer u ev) /\
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first u /\
(tail=[] \/ forall items,
floored_rows en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items ->
exists kept,floored_rows u bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo kept /\
forall q,List.In q kept ->List.In q items)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof Live as(Rd & _ & _).
pose proof Rd as((B & X) & CR).
pose proof B as(ev & rec & tail & root & stack & L & Nest & Spill & Launch & _).
pose proof(proj1 L)as(Ev & Cur & _).
assert(Cs:current_chain(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame (dec_clock x) en (dec_clock x) root stack ev rec tail l bs tx msg fence first Nest eq_refl
(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen & Cen & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bx as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest (conj Xen(conj Cen(fun a _=>eq_refl))) Buf)as Effects.
split.
2:{ apply(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E & R & _).
change(executing_stack_state en child prev)in S.
pose proof(proj1 S)as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
destruct(Effects u Site Call)as((((St & _) & _ & Obs) & Buffer) & _).
exact(conj(conj St Obs)Buffer). }
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(Effects u Site Call)as(((Xu & Cu & Ob) & _) & Owned & Rows).
assert(MG:memory_globals y=memory_globals u)by exact(f_equal(@memory_globals _)End).
assert(Cy:reserved_chain y bs tx msg fence first((ev,rec)::tail))
by exact(reserved_chain_mg u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(xinv_data u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:observed_equal(dec_clock x)y ev rec)by(intros a Cond;change(memory(state_frame y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(reserved_unchanged_chain start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].

destruct(preserve_driver_chains start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp & _).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End (read_packet_owned u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E & R & Ch).
pose proof(proj1(proj1 Xy))as(Et & Crt & _).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Crt in R;injection R as <-.
pose proof(chain_determined y ev rec _ Sp _ Ch)as Agree;injection Agree as <-.
apply(tail_separated_frame u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
intros parent prev I.
destruct(nested_records_above _ _ _ _ _ Nest parent prev I)as(Above & Fp).
assert(Hi:above_active_frame en u ev).
{ pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite frame_slot_offset in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }

pose proof(parked_allocations_high en u ev parent prev Hi Fp Above (proj1(proj2(proj1(proj2 Xen)))parent prev I))as Back.
destruct Rows as[->|Keep];[contradiction|].
pose proof(tail_separated_frame (dec_clock x) en tail bs pl rows n bo arr tx log buf address msg fence first lo
eq_refl (proj2(proj2 Live) ev rec tail Cs))as Init.
destruct(packet_live_rows en en parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
(Init parent prev I))as(items & R0 & Clear).
destruct(Keep items R0)as(kept & R1 & Sub).
apply(packet_from_rows u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo kept R1).
intros r Ir b len c k' Alloc;exact(Clear r (Sub r Ir) b len c k'(Back b len Alloc)).
Qed.

Lemma account_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
(forall root stack ev rec tail l u,
current_chain (dec_clock x) ev rec tail ->
reached Qz1e.entry_call start frame_dispatch_call en ->
nested_frames root stack ((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->placed_frame_buffer en ev ->
evaluate(frame_dispatch_call,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\placed_frame_buffer u ev) /\
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first u /\
(tail=[] \/ forall items,
floored_rows en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items ->
floored_rows u bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
refine(shrinking_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Run.
destruct(Body root stack ev rec tail l u Cs Site N J Buf Run)as(Packet & Read & Rest).
split;[exact Packet|split;[exact Read|]].
destruct Rest as[Nil|Keep];[now left|right].
intros items R;exists items;split;[exact(Keep items R)|auto].
Qed.
End Qz27d1.

Module Qz27d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1cfc Qz1efd Qz2064 Qz20c2 Qz20ba Qz12d2 Qzd4 Qz3 Qz1c1f Qz44f Qz1a9 Qz4a Qz1c5a Qz127b Qz23 Qz1305 Qz12bc Qz473 Qz1b51 Qzf21 Qzf26 Qz1300 Qz18 Qzdf7 Qz1374 Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz1cf9 Qz1cf8 Qz1e Qz12c1 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_buffer input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
let P:=fun s=>placed_frame_buffer s ev /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_preserves body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Buf & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)F)Buf)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Buf & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(buffered_phrase stmt x y ev rec fuel o Check Mx Fr (conj St Buf) Call Flow))|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Buf & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split.
{ apply(buffer_fields_transfer en z ev).
- exact(get_account_frame_keys en z _ (proj1(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Visit))) Get _ (or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold gas_cell;unfold buffer_offset in I.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
refine(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) (proj1 L) _ Kp Key Sp _ _ U V Get (N.le_trans _ _ _ Time T)).
all:try rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
- exact Buf. }
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.

Theorem selfbalance_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(forall h,reached main sys body h ->state_frame h=state_frame s ->w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
placed_frame_buffer s ev ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev) /\
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
split.
2:{ exact(selfbalance_dispatch_reads input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b
D Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call). }
refine(simple_packet_dispatch main sys s t root stack ev rec tail l 71 bs tx msg fence first (or_introl eq_refl) At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
destruct(selfbalance_buffer input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b
D Sys Site U V Time Floor Order N Lim Ch Th (TK h Site Eq)
(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))) Run Good)as(By & Jy & _).
exact(conj Jy By).
Qed.
End Qz27d2.

Module Qz27d3.
Import Qz21a6.
Import Qz8f2.
Import Qz218a.
Import Qz2182 Qzd52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2366 Qz205f Qz2064 Qz27d1 Qz1f4d Qz8b7 Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz23 Qz189a Qz1aac Qz133e Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qze3 Qz5 Qz1e Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.

Import Qz27d2 Qz20c4 Qz20c3 Qz2092.
Definition handled_account_step (s t:state 64 HostMemory.HostMemory) j bs tx:Prop:=
~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
((w2n b=49 \/w2n b=63 \/w2n b=59) \/
w2n b=60 \/ (w2n b=71 /\selfbalance_ready (frame_call_state(before_selection s)pc) bs tx)).

Lemma handled_account_iteration input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
metered_head x ->handled_account_step (dec_clock x) y j bs tx ->Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After KeyGap Past On Step Time Head Live Bx W (Ix0 & W0 & _) Meter (NC & pc & b & Pc & Fetch & Kind).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(account_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl (conj Ix0 W0))
as(Ix & child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Past))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
destruct Kind as[Kind|[Copy|(Code & Ready)]].
{ destruct(account_dispatch_packet input ctxt s0 k sys en u (w2n b) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Buf Fetch Call)as(A & B).
refine(conj A(conj B _)).
right;intros items Rows.
exact(account_dispatch_rows input ctxt s0 k sys en u (w2n b) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak first (n2w 0) address lo items
D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call). }
{ unfold w2w in Fetch;rewrite Copy in Fetch.
destruct(extcopy_dispatch_packet input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D (proj1(meter_ranges x en Meter eq_refl)) Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call)as(A & B).
refine(conj A(conj B(or_intror _))).
intros items Rows.
exact(extcopy_dispatch_rows input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak first (n2w 0) address lo items
D (proj1(meter_ranges x en Meter eq_refl)) Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call Before KeyGap After Rows). }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
pose proof (selfbalance_dispatch_packet input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak
D Sys Here U P TimeSys Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption]) Lo J Ix L Buf Fetch Call)as Out.
refine(conj(proj1 Out)(conj(proj2 Out)(or_intror _))).
intros items Rows.
refine(selfbalance_dispatch_rows input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak first (n2w 0) address lo items
D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt _ Lo J Ix L Rows Fetch Call).
intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption].
Qed.
End Qz27d3.

Module Qz27d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz1682 Qz20ae Qz20ad Qz20af Qz2084 Qz2082 Qz8b7 Qz189f Qzd7b Qz1a9 Qz8b1 Qz127b Qzd52 Qz1b51 Qz18 Qz1374 Qz15b0 Qz2c Qz81 Qz1981 Qz5 Qz1e Qz159 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Import ListNotations.

Lemma log_active_effects {F}(start en u:state 64 F) root stack ev rec tail l op bs tx msg fence first hp:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call en ->
160<=op<=164 ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
reserved_chain en bs tx msg fence first((ev,rec)::tail) ->
placed_frame_buffer en ev ->guest_arenas en ->copy_ready en ->scratch_log en ->
heap_ptr_at en hp ->w2n hp<=scratchStart ->
evaluate(frame_dispatch_call,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\placed_frame_buffer u ev) /\
log_footprint en u ev rec hp (log_heap hp).
Proof.
intros M Site Range Fetch Men N X C Buf Arena Ready Scratch Ptr Hi Call.
pose proof(scratch_log_storage en ev rec tail l hp X Ptr Hi Scratch)as Storage.
destruct(copy_cells en ev Buf Arena (Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
split.
- exact(log_packet_dispatch start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
- exact(log_protected_dispatch start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
Qed.

Lemma log_stable_handler (start:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo en op:
mapped start ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas en ->(forall ev,active_child en ev ->placed_frame_buffer en ev) ->
160<=op<=164 ->copy_ready en ->scratch_log en ->
stable_handler_at start bs pl rows n bo arr tx log buf address msg fence first lo op en.
Proof.
intros M Before After Arena Buf Range Ready Scratch u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(dispatch_counter_frame en u _ Men Bn (log_counters op Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Witness as(Pw & Rpe & Pfx & Pk).
pose proof Rpe as(hp & _ & _ & _ & H & A & Max & _).
destruct(log_active_effects start en u root stack ev rec tail l op bs tx msg fence first hp M Site Range Bn Men Nest Xen Cen
(Buf ev (proj1(proj1(proj1 Xen)))) Arena Ready Scratch H Max Call)
as(((Xu & Cu & Ob) & _) & _ & Bs & Ts & Keep & _ & stop & Top & Al & Span).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
exact(reserved_tables_across_older_frame en u bs tx msg fence first hp stop Pw Rpe H Top Al Span Bs Ts Dom Be Keep).
- intros parent prev I Back Live.
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp stop
Live H Top Al Span Before After Dom Be).
+ intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply J;cbn;tauto].
+ intros a _;exact(Keep a).
+ intros b len Alloc;left;exact(Back b len Alloc).
Qed.
End Qz27d4.

Module Qz27d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2083 Qz20af Qz27d4 Qz2092 Qz205f Qz2082 Qz1f4d Qz1c1f Qz450 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz23 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2c Qz5d5 Qz5f7 Qz10 Qz81 Qze3 Qz5 Qz1e Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Lemma log_packet_iteration input ctxt s0 k lower head x y j pc (b:word 8) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->160<=w2n b<=164 ->
metered_head x ->scratch_log en ->Head y /\banked_buffer_head start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Range Meter Scratch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
pose proof(proj1(meter_ranges x en Meter eq_refl))as Ready.
split.
- apply(stable_iteration start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
refine(log_stable_handler start bs pl rows n bo arr tx log buf address msg fence first lo en _ M Before After Arena _ Range Ready Scratch).
destruct Bx as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
intros ev Act;change(active_child x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold active_child in E,Act;rewrite E in Act;injection Act as <-;exact Buf.
- apply(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf Fe Gap.
destruct Live as((Full & C) & _).
destruct(proj1 Full)as(ev & rec & tail & root & stack & X & N & Spill & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame (dec_clock x) en (dec_clock x) root stack ev rec tail l bs tx msg fence first N eq_refl
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
change(executing_stack_state en child prev)in S.
pose proof(proj1 S)as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof Ca as(owns & (hp & _ & _ & _ & Ptr & _ & Hi & _) & _).
destruct(log_active_effects start en u root stack ev rec tail l (w2n b) bs tx msg fence first hp
M Site Range Fetch Men N Xa Ca Buf Ba Ready Scratch Ptr Hi Call)as((((St & _) & _ & Obs) & Buffer) & _).
exact(conj(conj St Obs)Buffer).
Qed.
End Qz27d5.

Module Qz27d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz1ab1 Qz2171 Qz1ef9 Qz1c09 Qz20c8 Qz8b7 Qz17c Qz138d Qz1a9 Qz18 Qz2ac Qz81 Qz54 Qz138e Qz5 Qz670 Qz1e Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.


Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).


Lemma blockhash_cache (a b:state 64 F):
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 64)) ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a ->
evaluate(frame_dispatch_call,a)=(None,b) ->C a ->C b.
Proof.
intros Ms Site Fetch (ev & rec & ca & cb & Fr & Low & Gap & St & _) Body Cache kb Key.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
assert(K:FLOOKUP(globals a)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & (h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & _).
assert(h=hp)by(change(heap_ptr_at a h)in H;change(heap_ptr_at a hp)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P;auto).
subst h.

pose proof Layout as(_ & _ & _ & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Max.
destruct(ancestor_sparse_dispatch start a b ev rec (n2w 64) bs Ms Site ancestor_byte_checked Fetch Fr Low Gap St Bs ltac:(lia) Body)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(cache_regions_frame (state_frame a)(state_frame b) hp hp ws item R (N.le_refl _) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).

+ intros c len q Seg Fit;apply W.
* specialize(Record c len Seg);unfold outside_ancestor,segment_apart,contained_word in *;lia.
* pose proof(cache_regions_fit (state_frame a) hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(ancestor_lookup_layout (state_frame a)(state_frame b) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Outside Bound;apply W;[exact Outside|lia].
Qed.
End Cache.
End Qz27d6.

Module Qz27d7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzdef Qz133c Qz2175 Qz20c8 Qz8b7 Qz17c Qz1a9 Qz23 Qz6ad Qz152c Qz1aac Qz1aad Qz1c74 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz5 Qz670 Qz1e Qz8f2 Qz6ac Qzc49 Qz1b71 Qz4f.
Import Qzdde Qz1576.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import ListNotations.

Theorem tload_cache input ctxt s0 k a out bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 92)) ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
sload_head_cache start (state_frame a) bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame out) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder D start Site Fetch (ev & rec & ca & cb & Fe & Low & Gap & St & Rp & _) Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0 & _ & _ & _ & Hp0 & Al & Hi0 & BT & TF & FM & MF & FH & Bs & Ts & _).
change(w2n heap_limit)with scratchStart in Hi0.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(block_key_address bs)+52<=scratchStart)by lia.
destruct(tload_hole_dispatch input ctxt s0 k a out ev rec kb(block_key_address bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_ & Keys & Wint).



refine(cache_dispatch_frame start bs pl rows n bo arr tx log buf msg fence first a out M Call (fun key I=>Keys key (in_or_app _ _ _ (or_introl I))) _).
intros key ws item hp old fresh warm Bind Work (_ & SK & KB & _) Ready Layout x End Cell.
rewrite Kb in Bind;injection Bind as <-.
pose proof Layout as(_ & _ & Max & _);change(w2n heap_limit)with scratchStart in Max.
apply Wint;[|lia].
destruct Cell as[(c & len & Seg & C)|Cell].
{ specialize(SK c len Seg);specialize(KB c len Seg).
unfold segment_apart in KB,SK;unfold contained_word in C;unfold tload_keep;lia. }
pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
split;[right;lia|].
destruct Cell as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold contained_word in C;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Key:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;apply Qzdef.active_key_region).
specialize(Away _ _ b len Key Seg);unfold segment_apart in Away;lia.
Qed.
End Qz27d7.

Module Qz27d8.
Import Qz1.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz2c.
Import Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1b4.
Import Qzde Qz4f Qz1b11 Qz127b Qz63 Qz5f7 Qz5d5 Qz189a Qze3.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz8b1 Qz188a Qz1895 Qz3c9 Qzd4 Qz1a9 Qz4a Qz54 Qz2ac.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe BBCopy Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.

Import Qz2175 Qz1c09 Qz20c4 Qz20c8 Qz1390 Qz670 Qz1321.
Theorem cache_memory_dispatch input ctxt s0 k (s t:state 64 HostMemory.HostMemory) v ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->read_memory_code s v ->
w2n sponge_frontier<=w2n bs ->Qz1be3.keccak_ready s ->
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
sload_head_cache start (state_frame t) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.
Proof.
intros Decl start Site Kind Sponge Kready M A X Buf Fetch (child & r & a & b & Fr & Lo & Gap & St & L) Call.
pose proof(proj1 X)as(E & R & _ & Bank);pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Ptr & Align & Lim & _).

destruct(memory_read_interval input ctxt s0 k s t v ev rec hp Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call)
as(_ & Keys & Interval).
refine(cache_dispatch_frame start bs pl rows n bo arr tx log buf msg fence first s t M Call Keys _).
intros kb world item top olds new hot _ (Room & _) _ Cache Layout q End Cell.
pose proof(proj1 Layout)as P;change(heap_ptr_at s top)in P.
unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
apply Interval;[|exact End].
destruct Cell as[(c & len & Seg & Cell)|Cell].
- unfold contained_word in Cell;destruct Seg as[(-> & _)|Seg];[lia|].
destruct Cache as(_ & _ & _ & Before & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia.
- pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
Qed.
End Qz27d8.

Module Qz27d9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz1efd Qz1f02 Qz1f0b Qz218d Qz218b Qz1f0d Qz1f0c Qz1c13 Qz1f01 Qz1f00 Qz8b7 Qze68 Qz3 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz4a Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qzdf7 Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz81 Qz11c8 Qz129a Qz54 Qz55 Qze3 Qz5 Qz1cf9 Qz1e Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_cache input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->cache_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall en z v,ext=true ->reached main sys (account_lookup_body ext) en ->
evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
guest_arenas en ->has_word en(strlit "addr")(ev+n2w 240)%w ->
(exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en) ->cache_prefix en ws item kb bs pl rows n bo arr tx log builder msg fence first ->cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
startup_stack t ev rec /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Work C0 Ext Run Good Low.
assert(Move:forall x y:state 64 HostMemory.HostMemory,state_frame y=state_frame x ->
startup_stack x ev rec /\cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
startup_stack y ev rec /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros x y Eq (St & C);exact(conj(startup_stack_data x y ev rec(f_equal (@memory_globals _)Eq)St)
(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq C)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(cache_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done & Saved & _)|(u1 & l1 & _ & S1 & M1 & B1 & C1 & _ & _ & _ & R1 & F1)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l1 t F1)].
destruct(cache_mask_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & C2 & _ & _ & A2 & _ & R2 & F2);apply(Move l2 l1 F2).
destruct(cache_access_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done & Saved & _)|(u3 & l3 & c & S3 & M3 & B3 & C3cache & _ & _ & Loc3 & R3 & F3)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l3 l2 F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ split;[exact(proj1(indexed_stack_phrase_flow chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Lf))|].
exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Lf C3cache). }
pose proof(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Logic.I C3cache)as C4cache.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(local_warm_prefix u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") ws item kb
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) C4cache A4 C4 E5)as C5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & _ & aa & ak & B5).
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
apply(Move last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
pose proof(cache_frame_eq u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Cz:cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ destruct ext.
- exact(Ext en z v eq_refl Site Body ltac:(lia) Arena5 Kaddr (ex_intro _ aa(ex_intro _ ak Ben)) Cen).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia) Work Sponge _ Kp Kb Kaddr Cen). }
assert(Post:exists a1 b1,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
destruct Ben as(_ & _ & (_ & Len) & Hen).
destruct(account_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia) Body)as(Hz & Lz).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1 & b1 & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(bal_inv_frame h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)as B6.
pose proof(proj1(proj1(proj2(proj2 B6))))as St6.
split.
- exact(proj1(proj1(proj2(proj2(balance_phrase h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct M6 B6 Tail Lf))))).
- exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(cache_frame_eq z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)).
Qed.
End Qz27d9.

Module Qz27da.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz27d9 Qz1f0d Qz219b Qz20ba Qz20c8 Qz3 Qz17c Qz1c1f Qz138d Qz44f Qz1a9 Qz23 Qz1305 Qz1b51 Qzf21 Qzf26 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qze3 Qz138e Qz5 Qz1c5c Qz1e Qz2198 Qz1d05 Qzde Qz4f Qz4a.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem balance_dispatch_cache input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame t) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
assert(K:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,s) (proj1 Ms) eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(cache_frame_eq t (state_frame t) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(simple_cache main sys s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(cache_frame_eq (state_frame s) h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct Kind as[->|[->| ->]].
- exact(account_tail_cache input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Work Ch0 ltac:(intros en z v E;discriminate E) Run Good Ty).
- exact(account_tail_cache input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Work Ch0 ltac:(intros en z v E;discriminate E) Run Good Ty).
- refine(account_tail_cache input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Work Ch0 _ Run Good Ty).
intros en z v _ AtCode Body Low _ Addr (aa & ak & _ & _ & _ & (RM & CacheCode & Idx) & _) CacheEn.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(ext_code_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
(ev+n2w 240)%w D Sys AtCode U V Low Floor Work CacheEn RM CacheCode Idx Order Addr Hi Fit Body).
Qed.
End Qz27da.

Module Qz27db.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cfc Qz2199 Qz219a Qz1f0d Qz219b Qz1c13 Qz20c0 Qz20c1 Qz1f07 Qz20c8 Qz3 Qz17c Qz1c1f Qz138d Qz44f Qz1a9 Qz8b1 Qz127b Qz23 Qz1305 Qz473 Qz1b51 Qzf21 Qzf26 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qze93 Qz31e Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz138e Qz5 Qz1e Qz12c1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem cache_extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
witness_cache_after_workspaces start ws ->cache_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Work Cache Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(cache_copy_lookup input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Sys Site Time Order Bh Live Floor U V Work Cache Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(cache_copy_tail u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r ws item kb Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(startup_stack_data last y ev rec(f_equal (@memory_globals _)Frame)St)(cache_frame_eq last y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cl)).
Qed.

Theorem extcopy_dispatch_cache input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame t) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(K:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,s) (proj1 Ms) eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(cache_frame_eq t (state_frame t) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(simple_cache main sys s t 60 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 8) At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(cache_frame_eq (state_frame s) h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
exact(cache_extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Work Ch0 Run Good).
Qed.
End Qz27db.

Module Qz27dc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz1ef9 Qz1c09 Qz20c9 Qz20b0 Qz2064 Qz20c8 Qz20d5 Qz8b7 Qz3 Qzf3d Qz46d Qz17c Qz46e Qz1 Qz138d Qz1a9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz472 Qzf46 Qz1321 Qzf Qz18 Qzf42 Qz1da Qz2e5 Qz2ac Qz40 Qz15af Qze93 Qze1 Qz81 Qz11c8 Qz54 Qz1742 Qz173a Qze3 Qz138e Qz5 Qz670 Qz1e Qz159 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).

Lemma priced_cache (a b:state 64 F) ev rec (op:word 8):
mapped a ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->C a ->C b.
Proof.
intros M Fr Low Gap St Price Fetch Body Cache kb Key.
assert(K:FLOOKUP(globals a)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & (h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & _).
assert(h=hp)by(change(heap_ptr_at a h)in H;change(heap_ptr_at a hp)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P;auto).
subst h.
destruct(priced_dispatch_footprint a b ev rec hp op Price Fetch M Fr Low Gap St H Max Body)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(cache_regions_frame (state_frame a)(state_frame b) hp hp ws item R (N.le_refl _) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).
+ intros c len q Seg Fit;apply W.
pose proof(cache_regions_fit (state_frame a) hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame (state_frame a)(state_frame b) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Cell;apply W;exact(lookup_layout_below (state_frame a) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Layout q Cell).
Qed.

Definition cache_transitions_for (head:state 64 F) cut (pending:state 64 F ->word 8 ->Prop):Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->cut<clock b ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->C a ->C b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->cut<clock b ->read_origin head a b ->~priced_stack_at a op ->pending a op ->C a ->C b).

Theorem cache_past head cut:
mapped head ->(cut<clock head ->enters_loop frame_guard (initial_frames head)=true ->C head) ->cache_transitions_for head cut (fun _ _=>True) ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)) ->
forall x,Qzf46.driver_prefix head x ->cut<clock x ->reached driver head frame_loop x /\(enters_loop frame_guard x=true ->C x).
Proof.
intros Mh Seed (Finish & Other) Warm x Past.
induction Past as[|u v Past IH On Iter];intro Bound.
- split;[apply reaches_frame_loop|exact(Seed Bound)].
- destruct(frame_loop_enter u On)as(w & Guard & NZ & Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At & Live).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter (or_introl eq_refl))]|].
intro Again.
assert(Origin:forall a b,state_frame a=state_frame(dec_clock u) ->state_frame b=state_frame v ->
clock b=clock v ->read_origin head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On).
destruct(iteration_launch_results driver head _ v (path_code _ _ (proj1 Mh) _ _ Inside) Inside Iter)
as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
+ assert(Go:~has_word fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(frame_loop_enter _ Again)as(ww & Test & Pos & _).
pose proof(leave_word (dec_clock u) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Test;rewrite Go in Test;injection Test as <-;contradiction Pos;reflexivity. }
change(C fin).
apply(Finish mid fin Site Done End Bound (Origin mid fin Frame eq_refl eq_refl));[|exact Go|unfold sload_head_cache;rewrite Frame;exact Live].
intros(Kind & Clean);apply Go.
assert(Epi:forall ep,evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid).
{ destruct Clean as[Ok|(z & Snap & Count)];intro ep;[exact(clean_epilogue_state mid ep (path_code _ _ (proj1 Mh) _ _ Site) Ok)|exact(matched_epilogue_state mid ep z (path_code _ _ (proj1 Mh) _ _ Site) Snap Count)]. }
destruct(framed_root_finish_evaluation mid fin Done Epi Kind End)as(ep & Same & Exit).
exact(root_finish_clears_go ep fin Exit).
+ set(a:=frame_call_state(before_selection(dec_clock u))pc)in *.

destruct(frame_fetch_byte a out Body)as(op & Fetch).
change(C out).
destruct(classic(priced_stack_at a op))as[Price|No].
* destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock u)a eq_refl
(Warm u Past On ltac:(exact(N.lt_trans _ _ _ Bound Strict))))as(ev & rec & ca & cb & Fr & Lo & Gap & Stack & _).
exact(priced_cache a out ev rec op (path_mapped _ _ _ _ Mh Site) Fr Lo Gap Stack Price Fetch Body Live).
* exact(Other a out op Site Fetch Body Bound (Origin a out eq_refl eq_refl eq_refl) No Logic.I Live).
Qed.
End Cache.

Theorem sload_caches_from_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo:
mapped head ->(cut<clock head ->enters_loop frame_guard (initial_frames head)=true ->
sload_head_cache start (state_frame head) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
cache_transitions_for start bs pl rows n bo arr tx log buf msg fence first head cut (fun _ _=>True) ->
sload_cache_steps start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Seed Past Steps x y en u P On Run Next Time _ _ _ _.
pose proof(evaluate_clock _ _ _ _ Run)as Lt;change(clock y<=clock x-1)in Lt.
refine(proj2(cache_past start bs pl rows n bo arr tx log buf msg fence first head cut M Seed Steps _ x P ltac:(lia))On).
intros z Q G T;destruct(Past z Q G T)as(_ & _ & _ & Warm & _);exact Warm.
Qed.


Import Qz2090 Qz27d6 Qz2175 Qz27d7.

Import Qz27d8 Qz20c4 Qz20f8 Qz2092 Qz208f Qz1f4d Qz127b Qz63 Qz188a Qz5d5 Qz5f7 Qz189a Qz44f Qz2065.
Import HostMemory.
Import Qz27da Qz219b Qz3d1 Qz1310 Qz1aac Qz1b51 Qz4a Qz1c1f Qz8b1.
Import Qz27db Qz20fb BBCopy.

Definition cache_account_case (a:state 64 HostMemory.HostMemory) bs tx (v:N) :=
(v=49 \/v=63 \/v=59) \/ v=60 /\copy_ready a \/ v=71 /\selfbalance_ready a bs tx.

Definition cache_direct_case a bs tx msg fence first v:=
cache_account_case a bs tx v \/ 160<=v<=164 /\cache_log_ready a bs tx msg fence first.

Definition cache_transitions (start:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf msg fence first head cut :=
cache_transitions_for start bs pl rows n bo arr tx log buf msg fence first head cut (fun a op=>List.In (w2n op) packet_writers /\ w2n op<>60 /\ ~cache_direct_case a bs tx msg fence first (w2n op)).

Theorem system_cache_steps input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=cut ->past_meter head (cut+1) ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
witness_storage_cache head bs ws item ->witness_cache_after_workspaces start ws ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
cache_transitions start bs pl rows n bo arr tx log buf msg fence first head cut ->
sload_cache_steps start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start M Base Sponge U P Le Meter Sys Path TimeSys Cache Work Past Steps.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Path))as Mh.
refine(sload_caches_from_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo Mh _ Past _).
2:{
destruct Steps as(Finish & Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin No _.
pose proof Origin as(pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict).
destruct(Past pre Prefix On ltac:(lia))as(((Full & Own) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buf & _) & Index & Warm & _).
pose proof(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(dec_clock pre)a Frame Warm)as Live.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Path At))as Site.
destruct(classic(read_arithmetic op))as[Ar|Ar].
- exact(arithmetic_cache bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k a b op D M Site Ar Fetch Live Run).
- destruct(classic(w2n op=64))as[B|B].
+ unfold w2w in Fetch;rewrite B in Fetch.
exact(blockhash_cache start bs pl rows n bo arr tx log buf msg fence first a b M Site Fetch Live Run).
+ destruct(classic(w2n op=92))as[T|T].
* unfold w2w in Fetch;rewrite T in Fetch.
exact(tload_cache input ctxt s0 k a b bs pl rows n bo arr tx log buf msg fence first D Site Fetch Live Run).
* destruct(classic(read_memory_code a(w2n op)))as[Mem|Miss].
2:{ destruct(classic(cache_direct_case a bs tx msg fence first (w2n op)))as[Account|Rest].
2:{ apply(Other a b op At Fetch Run Time Origin No);split.
2:{ split;[|exact Rest]. intro Copy;apply Rest;left;right;left.
exact(conj Copy(proj1(meter_ranges pre a (Meter pre Prefix On ltac:(lia)) Frame))). }
destruct(memory_partition a _ Miss (pending_read_byte a op Ar B T No))as[Writer|(_ & Bad)];[exact Writer|].
exfalso;exact(proj2(proj2(meter_ranges pre a (Meter pre Prefix On ltac:(lia)) Frame)) _ Bad). }
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(Own ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
destruct Account as[Account|(Range & Logs)].
2:{ pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Path)(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(A:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Frame;exact Arena).
assert(F:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buf).
pose proof(proj1(meter_ranges pre a (Meter pre Prefix On ltac:(lia)) Frame))as Span.
exact(log_dispatch_cache start a b root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
M Site Range Fetch N Xa F A Span Logs Run). }
destruct Live as(child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
pose proof(indexed_handles_frame (dec_clock pre) a _ _ _ _ _ _ _ _ _ _ _ _ Frame Index)as Ix.
unfold w2w in Fetch;destruct Account as[Kind|[(Code & Span)|(Code & Ready)]].
{ exact(balance_dispatch_cache input ctxt s0 k sys a b (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Kind Sys (reached_trans _ _ _ _ _ _ Path At) U P TimeSys Sponge Order N
Lo (conj Xa(conj Ca(fun addr _=>eq_refl))) Ix L Fetch Run). }
{ rewrite Code in Fetch.
assert(Buffer:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buf).
exact(extcopy_dispatch_cache input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Span Buffer Sys (reached_trans _ _ _ _ _ _ Path At) U P TimeSys Sponge Order N
Lo (conj Xa(conj Ca(fun addr _=>eq_refl))) Ix L Fetch Run). }
rewrite Code in Fetch;destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
exact(selfbalance_dispatch_cache input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak
D Sys (reached_trans _ _ _ _ _ _ Path At) U P TimeSys Sponge Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo (conj Xa(conj Ca(fun addr _=>eq_refl))) Ix L Fetch Run). }
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Path)(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Fr:state_frame a=state_frame pre)by exact Frame.
assert(A:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Fr).
assert(E:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Fr).
assert(F:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Fr).
unfold w2w in Fetch.
exact(cache_memory_dispatch input ctxt s0 k a b (w2n op) ev rec bs pl rows n bo arr tx log buf msg fence first
D Site Mem Sponge (keccak_ready_at_dispatch start a M Base Site) (path_mapped _ _ _ _ M Site) A E F Fetch Live Run).
}
intros Bound On.
destruct(Past (initial_frames head) (prefix_entry head) On Bound)as(_ & _ & _ & Warm & _).
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(dec_clock(initial_frames head))head eq_refl Warm)as(ev & rec & ca & cb & _ & _ & _ & _ & L).
exact(system_sload_cache_seed input ctxt s0 k sys driver head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item
D Sys Path Cache Work (proj1 L)).
Qed.
End Qz27dc.

Module Qz27dd.
Import Qz31b Qz8f2 Qz20c8.
Import Qz27d3.
Import Qz20d5 Qz20d4 Qzd52.
Import Qz20b7 Qz27d5 Qz20af Qz20b2 Qz20d1 Qz3 Qz20cc Qz20d0.
Import Qz20cb.
Import Qz209f Qz2097.
Import Qz2093.
Import Qz1.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz2c.
Import Qz18.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1b4.
Import Qz1b11 Qz127b Qz63 Qz5f7 Qz5d5 Qz189a Qze3.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz8b1 Qz188a Qz1895 Qz3c9 Qzd4 Qz1a9 Qz4a Qz54 Qz2ac.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe BBCopy Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2092 Qz2090 Qz208f Qz3b9 Qz130e Qz12fe Qz1742 Qz15af Qz205f Qz1f4d Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz8c Qz15ac Qzfb0 Qz6f6.
Import ListNotations.
Import Qz20f8 Qz27dc Qzc0d Qz11c8.
Definition funded_read_bytes:list N:=after_accounts.
Lemma funded_writer_byte v:List.In v packet_writers ->v<>49 ->v<>59 ->v<>60 ->v<>63 ->List.In v funded_read_bytes.
Proof.
intros W A B C D.
assert(T:forallb(fun x=>existsb(N.eqb x)(49::59::60::63::funded_read_bytes))packet_writers=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)T v W)as In;apply existsb_exists in In as(u & U & E).
apply N.eqb_eq in E;subst u;destruct U as[<-|[<-|[<-|[<-|U]]]];congruence || assumption.
Qed.

Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Definition funded_reads (head:state 64 HostMemory.HostMemory) lower:Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->clock b=lower ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->clock b=lower ->read_origin head a b ->RH a ->~read_memory_code a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) ->
(160<=w2n op<=164 ->~log_ready a bs tx msg fence first) ->
(~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~indexed_opcode_case a op ->~priced_stack_at a op ->List.In(w2n op)funded_read_bytes ->
(forall ev,active_child a ev ->cell_nat a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~warm_dispatch_case a op ->~priced_stack_at a op ->List.In(w2n op)funded_read_bytes ->W b)).



End Residual.
Section JointSteps.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Earlier:=(earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo).

Definition handled_log_step {F}(s t:state 64 F) j bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
let en:=frame_call_state(before_selection s)pc in
eval en frame_opcode_fetch=Some(ValWord(w2w b)) /\160<=w2n b<=164 /\(scratch_log en \/prepared_log en bs pl rows n bo arr tx log buf address msg fence first lo).

Definition funded_packet_steps (start head:state 64 HostMemory.HostMemory) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->clock y=lower ->metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->funded_pending (dec_clock x)y j ->~handled_log_step (dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo ->
~handled_account_step (dec_clock x)y j bs tx ->Head y /\banked_buffer_head start y).


(* For reads and packet writes above the cut the successor itself belongs
   to Earlier. Only the exact boundary needs a new preservation proof.
   Gas and cache steps may use the meter on strictly earlier inputs. *)
Lemma earlier_read_successor cut a b:
Earlier cut ->read_origin head a b ->cut<clock b ->
read_head bs pl rows n bo arr tx log builder msg fence first b.
Proof.
intros Past (pre & next & Prefix & On & Run & Active & _ & Frame & Eq & _) Strict.
destruct(Past next (Qzf46.prefix_next head pre next Prefix On Run) Active ltac:(lia))
as(_ & _ & Ix & Warm & _).
exact(read_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock next) b Frame (conj Ix Warm)).
Qed.

Definition boundary_meter (start head:state 64 HostMemory.HostMemory) cut bs tx:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut+1 ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
sload_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.

(* A cache obligation only for SLOAD dispatches on active, continuing iterations. *)
Definition boundary_cache (start head:state 64 HostMemory.HostMemory) cut bs pl rows n bo arr tx log buf msg fence first:=
forall x y en u,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut+1 ->reached frame_iteration(dec_clock x)frame_dispatch_call en ->
eval en frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->clock y<=clock u ->
sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.

Definition funded_steps lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->
(past_meter head (cut+1) ->
(boundary_cache start head cut bs pl rows n bo arr tx log buf msg fence first \/
cache_transitions start bs pl rows n bo arr tx log buf msg fence first head cut) /\
boundary_meter start head cut bs tx) /\
(past_meter head cut ->funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
funded_reads bs pl rows n bo arr tx log builder msg fence first head cut).

Definition beacon_steps lower:Prop:=
memory_steps start head bs pl rows n bo arr tx log buf address msg fence first lo lower \/funded_steps lower.

Theorem funded_meter_from_earlier lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped start ->base_addr start=n2w sourceBase ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(exists n,reflected_potential 1 head=Some n /\n<=30000002) ->
(forall ev,active_child head ev ->len_aligned head ev) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n sponge_frontier<=w2n bs ->
(exists ws item,witness_storage_cache head bs ws item /\witness_cache_after_workspaces start ws) ->
funded_steps lower ->forall cut,lower<=cut ->Earlier cut ->past_meter head cut.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge (ws & item & Init & Workspaces) Steps.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose (CacheAt:=fun c=>sload_cache_steps start head c bs pl rows n bo arr tx log buf msg fence first).
assert(MeterAt:forall cut,lower<=cut ->Earlier cut ->meter_steps head (cut+1) ->CacheAt (cut+1) ->
meter_steps head cut /\CacheAt cut).
{ intros cut Le EarlierAt Advances Older.
assert(Prev:past_meter head (cut+1))by exact(meter_past head (cut+1) (meter_initial head Meter Aligned) Advances).
destruct(proj1(Steps cut Le EarlierAt) Prev)as(Cases & Pending).
assert(Next:sload_meter_steps start head cut bs tx).
{ intros x y Prefix On Run Active Time Bank Arena base credit Live Cap j Work Kind.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
- exact(Pending x y Prefix On Run Active Eq Bank Arena base credit Live Cap j Work Kind).
- destruct(Advances x y Prefix On Run Active ltac:(lia) base credit Live Cap)as(remaining & (Gas & Align) & Bound).
split;[exact Align|intros e _ _ _ _;exists remaining;auto]. }
assert(Cache:sload_cache_steps start head cut bs pl rows n bo arr tx log buf msg fence first).
{ destruct Cases as[Done|Rest].
- intros x y en u Prefix On Run Active Time.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+ exact(Done x y en u Prefix On Run Active Eq).
+ exact(Older x y en u Prefix On Run Active ltac:(lia)).
- rewrite Equal in B0,M,Root,Sys,Rest,U,P,EarlierAt,Workspaces |- *.
exact(system_cache_steps input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower
Decl M B0 Sponge U P Le Prev Sys Path TimeSys Init Workspaces EarlierAt Rest). }
split;[|exact Cache].
assert(StepAt:local_meter_steps start head cut).
{ assert(Block:forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x).
{ intros x Pr On Time;destruct(EarlierAt x Pr On Time)as((_ & Owned & _) & _).
exact(block_at_packet x bs tx msg fence first Owned). }
rewrite Equal in B0,M,Root,Sys,Cache,Next,U,P,EarlierAt,Workspaces |- *.
exact(writer_meter_sound input ctxt s0 k head cut Decl M Root Block
(self_meter_sound input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M Root Sponge U P Le EarlierAt
(account_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M Sys Path TimeSys Sponge U P Le EarlierAt
(log_meter_sound (set_clock k s0) head cut bs pl rows n bo arr tx log buf address msg fence first lo M Root EarlierAt
(tstore_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M B0 Sys Path TimeSys U P Journal After EarlierAt
(sload_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M B0 Sys Path TimeSys U P EarlierAt Cache Next)))))). }
pose proof(local_meter_sound start head lower cut M B0 Root U P Le
(fun x Pr On Time=>proj1(proj2(EarlierAt x Pr On Time))) StepAt)as Transition.
exact Transition. }
intros cut Le EarlierAt.
assert(Go:forall d c,clock head<=c+d ->cut<=c ->meter_steps head c /\CacheAt c).
{ induction d as[|d IH]using N.peano_ind;intros c Span High.
- split.
+ intros x y Prefix On Run Active Time.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached head y
(Qzf46.prefix_next head x y Prefix On Run)));lia.
+ intros x y en u Prefix On Run Active Time.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached head y
(Qzf46.prefix_next head x y Prefix On Run)));lia.
- destruct(IH (c+1) ltac:(lia) ltac:(lia))as(Adv & Cache).
refine(MeterAt c ltac:(lia) _ Adv Cache).
intros x Prefix On Time;exact(EarlierAt x Prefix On ltac:(lia)). }
exact(meter_past head cut (meter_initial head Meter Aligned)
(proj1(Go (clock head) cut ltac:(lia) (N.le_refl _)))).
Qed.

Theorem beacon_steps_sound lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped start ->base_addr start=n2w sourceBase ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(exists n,reflected_potential 1 head=Some n /\n<=30000002) ->
(forall ev,active_child head ev ->len_aligned head ev) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n sponge_frontier<=w2n bs ->
(exists ws item,witness_storage_cache head bs ws item /\witness_cache_after_workspaces start ws) ->
beacon_steps lower ->memory_steps start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge Seed [Direct|Steps];[exact Direct|].
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
intros cut Le EarlierAt.
pose proof(funded_meter_from_earlier lower input ctxt s0 k sys Decl Equal M B0 Sys Path TimeSys U P
Meter Aligned Journal After Before KeyGap Sponge Seed Steps cut Le EarlierAt)as Past.
destruct(proj2(Steps cut Le EarlierAt) Past)as(Packet & Finish & Dispatch).
split;[|split].
2:{ intros a b At Done Run Time Origin Other Go Live.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
- exact(Finish a b At Done Run Eq Origin Other Go Live).
- exact(earlier_read_successor cut a b EarlierAt Origin ltac:(lia)). }
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y (Qzf46.prefix_next head x y Prefix On Eval) Active ltac:(lia))
as(Sep & Buf & _);exact(conj Sep Buf). }
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(handled_log_step (dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC & pc & b & Pc & Fetch & Range & Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank |- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(log_prepared_iteration input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia) Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(log_packet_iteration input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia) Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(handled_account_step (dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank |- *.
exact(handled_account_iteration input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia) Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No & pc & b & Pc & Fetch & NE & NS & Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_ & Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(meter_ranges x (dec_clock x) Bound eq_refl)) _ Bad).
- intros a b op At Fetch Run Time Origin Live No A D B C Self.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
2:{ destruct(earlier_read_successor cut a b EarlierAt Origin ltac:(lia))as(Ix & Warm).
split;intros;assumption. }
pose proof Origin as(pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict).
destruct(meter_ranges pre a (Past pre Prefix On ltac:(lia)) Frame)as(Copy & _ & Safe).
assert(Not60:w2n op<>60)by(intro H;exact(C H Copy)).
assert(Classify:read_writer a(w2n op) ->List.In(w2n op)funded_read_bytes).
{ intros[W|(_ & Bad)];[exact(funded_writer_byte _ W A B Not60 D)|exfalso;exact(Safe _ Bad)]. }
destruct(classical_dec(160<=w2n op<=164 /\log_ready a bs tx msg fence first))as[(Range & Ready)|Other].
{ destruct(log_read_head start head lower cut bs pl rows n bo arr tx log buf address msg fence first lo a b op
M B0 U P Root Le EarlierAt Past At Fetch Run Time Origin Live Range Ready)as(I & W).
split;intros;assumption. }
destruct(Dispatch a b op At Fetch Run Eq Origin Live No A D B Not60 Self
(fun Range Ready=>Other(conj Range Ready)))as(I & W).
split;[intros Ar H J K L R;exact(I Ar H J K L(Classify R))|
intros Ix Ar H J K L R;exact(W Ix Ar H J K L(Classify R))].
Qed.
End JointSteps.
End Qz27dd.

Module Qz27de.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz27dd Qz1f39 Qz1f0d Qz20c8 Qz1f38 Qz1c09 Qz1c13 Qz1f1e Qz8b7 Qz138d Qzf46 Qz1b4 Qzf Qz189a Qz1da Qz81 Qz1 Qzd4.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import Qz5 Qz18 Qz54 Qz2e5.
Local Opaque evaluate guest_table guestAst.

Lemma layout_head_cache (start x:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb:
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.
Proof.
intros Key (ws & item & L & Work & _ & Placed & _ & Prefix & Gap & _) k K.
change(FLOOKUP(globals x)evm_key_name=Some(ValWord k))in K;rewrite Key in K;injection K as <-.
exists ws,item;split;[exact Work|split].
2:{ exact(cache_frame_eq x (state_frame x) ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first eq_refl Prefix). }
intros b len [(-> & ->)|Seg].
- destruct Placed as(beg & last & Min & tab & bound & kinds & live & child & Slot & End & _).
pose proof(proj1 Prefix)as(hp & _ & _ & _ & _ & _ & (_ & Ptr) & _ & Below & _).
unfold gas_cell in Ptr;rewrite Slot in Ptr;injection Ptr as ->;left;lia.
- destruct(Gap bs 80 b len (or_introl(conj eq_refl eq_refl)) Seg);[now right|now left].
Qed.
End Qz27de.

Module Qz27df.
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
Import Qzd4 Qz3 Qz17c Qz1 Qz1884 Qz2ee Qz3c4 Qz3e4 Qz1a9 Qz2c2 Qzde Qz8b1 Qz473 Qz18 Qz2c Qz10 Qz3d2 Qze93 Qz81 Qz54 Qz165f Qz5 Qz1c5c Qz1c5d Qzc Qz3b9 Qz3c3 Qz149 Qze63.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

(* The exception handler only needs three globals, independently of
   stack placement or the location of the storage key. *)
Lemma exception_keys_credit {F}(x z:state 64 F) ev rec err rv:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->empty_word x ->
has_word x(strlit "err")err ->evaluate(function_body guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur (empty & Empty) Arg Body.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell x ev 64)as[reg]eqn:R;destruct(gas_cell x ev 192)as[spill]eqn:S;destruct(gas_cell x ev 184)as[spent]eqn:P.
pose proof(frame_slot_read x ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R)as Left.
pose proof(frame_slot_read x ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,cell_nat;rewrite R,S.
exact(handler_spendable_bound x z ev rec empty err reg spill spent rv (proj1 M) Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.

Lemma simple2_credit_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->

let Q:=fun y:state 64 F=>spendable y ev<=spendable a ev /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
spendable y ev<=spendable a ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->active_child out ev /\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\spendable out ev<=spendable a ev.
Proof.
intros Live Site Fetch M Fe Gap Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[unfold spendable,cell_nat,gas_cell;now rewrite(f_equal (@memory 64 _) SF:memory y=memory x)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals a)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code a);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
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
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & Cz & _);exact(conj Ez(conj Cz Wz)).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
split;[unfold active_child;rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Ez|].
split;[rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Cz|].
change(spendable(state_frame out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _ (exception_keys_credit entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec) Qz).
Qed.
End Qz27df.

Module Qz27e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import Qz2098 Qz2093 Qz2092 Qzd4 Qz1893 Qz188f Qzfb0 Qzf2 Qz4a Qzde Qz3d1 Qz8b1 Qz1374 Qz4b6 Qz5 Qz3be Qz3b9 Qz3c3 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.

(* The caller can expand its memory before forwarding gas. Its new length
   must be aligned, but need not equal the original length. The two units
   pay for the additional frame and its possible runnable bit. *)
Theorem launch_credit {F}(s t:state 64 F) ev rec tail origin stack base n child fresh kind msg:
nested_frames origin stack ((ev,rec)::tail) ->current_chain s ev rec tail ->
active_child t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->
frame_record child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->
kind<>n2w 0 ->frame_link t fresh ev rec kind msg ->
len_aligned t ev ->len_aligned t child ->
observed_equal s t ev rec ->runnable_bit s ev rec=1 ->
spendable t ev+spendable t child+2<=spendable s ev ->
metered_frame s base n ->aligned_at t base /\exists next,gas_potential t next /\next<=n.
Proof.
intros Nest (Es & Rs & Spill) Et Rt Frame Room Below NZ Link Parent Child Obs On Drop
(Input & e & r & A & C & Al & Ch & Kind).
unfold active_child in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as <-;rewrite Rs in C;injection C as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
split.
- destruct(observed_alignment s t base ev rec Gap Ch Kind Obs)as(Old & Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _ (proj1(proj2 Link)) Parent Old).
unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:chain_footprint tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ Old)as(G & _);exact(parent_cells_above parent prev older (w2n ev+280) G ltac:(lia))end. }
assert(Same:chain_weight t tail=chain_weight s tail).
{ apply(total_footprint s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ Nest)) Obs)as End.
assert(N:n=chain_weight s ((ev,rec)::tail)).
{ apply(potential_determined s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh ((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
exists(chain_weight t((child,fresh)::(ev,rec)::tail));split.
+ exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
+ rewrite N.
change(spendable t child+1+runnable_bit t child fresh+
(spendable t ev+1+runnable_bit t ev rec+chain_weight t tail)<=
spendable s ev+1+runnable_bit s ev rec+chain_weight s tail).
assert(Bit:forall f q,runnable_bit t f q<=1)by(intros;unfold runnable_bit;destruct(_ && _)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
Qed.
End Qz27e0.

Module Qz27e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz27e0 Qz2092 Qz20a1 Qz1f4d Qz1893 Qz188a Qzfb0 Qzf2 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz3d1 Qz8b1 Qz127b Qzf Qz18 Qz186f Qz1374 Qz2e5 Qz2c Qz2ac Qz10 Qz1afa Qz81 Qz54 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Definition launch_result {F}(s t:state 64 F) ev rec:Prop:=
observed_equal s t ev rec /\len_aligned t ev /\
((active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev) \/
exists child fresh kind msg,
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
frame_record child /\w2n fresh+104<=w2n child /\w2n child+280<=w2n rec /\
kind<>n2w 0 /\frame_link t fresh ev rec kind msg /\len_aligned t child /\
spendable t ev+spendable t child+2<=spendable s ev).

Lemma launch_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1e.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached Qz1e.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
launch_result en u ev rec) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct(frame_iteration_split(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
pose proof(reached_iteration_dispatch _ _ (dec_clock s)t j pc (proj1 Ms)(reached_root _ _) Run Work NC Pc)as LocalSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
assert(Result:launch_result s t ev rec).
{ change(launch_result en (state_frame t) ev rec);rewrite End.
exact(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest (conj E(conj R Spill)) Live Aligned Fetch Call). }
destruct(runnable_or_cleanup(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs & Len & [(Et & Rt & Pay)|(child & fresh & kind & msg & Et & Rt & FrC & Room & Below & NZ & Link & LenC & Pay)]).
- split.
+ exact(stationary_alignment s t base credit ev rec Meter E R Gap Obs Et Rt (or_intror Len)).
+ intros _ _ _ _ _;exact(nested_credit s t ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) Pay (proj1 Meter)).
- destruct(launch_credit s t ev rec tail root stack base credit child fresh kind msg Nest (conj E(conj R Spill)) Et Rt FrC Room Below NZ Link Len LenC Obs (Ready ev rec E R) Pay Meter)as(Align & Next).
split;[exact Align|intros _ _ _ _ _;exact Next].
Qed.
End Qz27e1.

Module Qz27e2.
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
Import Qz47f Qz27df Qz27e1 Qz3 Qz1 Qz2ec Qz2ee Qz1893 Qz188b Qzfb0 Qz1a9 Qz4a Qz2c2 Qzde Qz8b1 Qz480 Qz18 Qz2c Qz10 Qz81 Qz54 Qz474 Qz165f Qz5 Qz1c5c Qzc Qz3c3 Qze63.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma activation_route op:List.In op [240;241;242;244;245;250] ->
exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf(activation_name op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;reflexivity. Qed.

Definition launch_fault {F}(a z:state 64 F) ev rec:Prop:=
active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word z /\observed_equal a z ev rec /\len_aligned z ev /\spendable z ev<=spendable a ev.

Theorem activation_credit_dispatch {F} op main(start a out:state 64 F)ev rec:
List.In op [240;241;242;244;245;250] ->
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return r),y) ->
launch_result a y ev rec) ->
(forall h y exn,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
launch_fault a y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->launch_result a out ev rec.
Proof.
intros Kind Site Fetch M Fe Gap Success Failed Call.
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
change(launch_result a (state_frame z) ev rec);rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(handler_exception_gen main start en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Bad:launch_fault a z ev rec)by(change(launch_fault a (state_frame z) ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval)).
destruct Bad as(Ez & Cz & Bz & Obs & Len & Pay).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(launch_result a (state_frame out) ev rec);rewrite End.
pose proof(proj1(proj2 Fe))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split.
+ intros p Hit;rewrite <- (Obs p Hit);apply Words;split;[|exact(proj2 Hit)].
intros i I;apply separated_live_slot;[exact(observation_outside ev rec p Gap (proj1 Hit))|lia|cbn[List.In]in I;lia].
+ split.
* refine(len_aligned_keep z u ev Len _);apply Words.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
* left;change(active_child u ev /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\spendable u ev<=spendable a ev).
unfold active_child;rewrite !Keys by(cbn;auto).
exact(conj Ez(conj Cz(N.le_trans _ _ _ (exception_keys_credit entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec) Pay))).
Qed.
End Qz27e2.

Module Qz27e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2093 Qz27e2 Qz27e1 Qz2092 Qz1f4d Qz3 Qz188a Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz480 Qz127b Qzf Qz18 Qz186f Qz1374 Qz2c Qz2ac Qz10 Qz81 Qz54 Qz5 Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Theorem activation_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1e.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
List.In(w2n b)[240;241;242;244;245;250] ->
(forall en u root stack ev rec tail,
reached Qz1e.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
forall h y r,reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,y) ->
clock t<=clock y ->
match r with
| Some(panSem.Return _) =>launch_result en y ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->launch_fault en y ev rec
| _ =>True
end) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run Bank Arena Meter Limit Work NC Pc Fetch Kind Rule.
refine(launch_meter_event start s t base credit j pc b M At On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
specialize(Rule en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call).
refine(activation_credit_dispatch (w2n b) frame_dispatch_call en en u ev rec Kind (reached_root _ _)
Fe (path_mapped _ _ _ _ M Caller) Fr Gap _ _ Call).
- intros h y r Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Call Eval))).
- intros h y exn Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Call Eval)) eq_refl).
Qed.
End Qz27e3.

Module Qz27e4.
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
Import Qz1bf8 Qz1bf7 Qz1bf4 Qz8b7 Qz1 Qze05 Qzfb0 Qz1300 Qz186f Qz2c.
Import Qz1c5b Qz1bf1 Qz1efd Qz21bc Qz21be Qz229a Qz2244 Qz2558 Qz1ebf Qz252f Qz2559 Qzd4 Qz3 Qz1c1f Qz44f Qz184e Qz4a Qz23 Qz1305 Qzd52 Qz12bc Qz473 Qz1b51 Qzf21 Qzf26 Qz18 Qz177b Qzdf7 Qz1374 Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qze3 Qz5 Qz1cf9 Qz1e Qz1577 Qz129f Qz4f.
Import Qz54.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Theorem readable_self_metered input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first cm target aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_selfbalance)h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
transaction_fields_after_record h tx ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
rj_inv h ev rec tail l bs tx msg fence first h ->
indexed_stack_state h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(separated_block_account_key bs target \/created_key h bs tx msg fence first target) ->
evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
len_aligned h ev ->rj_inv h ev rec tail l bs tx msg fence first t /\metered_stack h t ev rec.
Proof.
intros D start main Sys AtH Time Order Fields Linked N Lim Ptr Target Live IS Sponge U P TK Run Good Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys AtH)as Root.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Live0:aligned_stack h ev rec)by exact(conj(proj1(proj1 Live))Al).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;split;[apply(checked_stack_keep h mid h root stack ev rec tail l bs tx msg fence first balance_fee 2 _ eq_refl Ms N Live Fee)|apply(metered_phrase balance_fee h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee)];destruct o;exact Good || contradiction. }
pose proof(checked_stack_keep h mid h root stack ev rec tail l bs tx msg fence first balance_fee 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(metered_phrase balance_fee h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee Logic.I)as Credit.
pose proof(indexed_stack_phrase_flow balance_fee h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:gas_cell mid ev 112=Word cm).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid cm 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite (frame_slot_offset ev j) in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached(function_body guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:Qz81.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(indexed_stack_transfer mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(rj_frame mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Ka:has_word en(strlit "addr")target)by(unfold has_word,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
assert(LL:linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first ev aa ak).
{ exact(proj2(linked_frame_transfer mid en ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(linked_phrase_flow balance_fee h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Ms Fr
(conj(proj1 IS) Linked) Fee Logic.I))). }
assert(Get:rj_inv h ev rec tail l bs tx msg fence first z /\
forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q).
{ destruct TK as[Sep|TK].
{ assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1(proj2 ISe))))Mode)as(Kp & Kb).
split.
- exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Root GetAt) U P Body ltac:(lia) N Ien(proj1 LL)Sponge target Kp Kb Ka Spen SpLo SpRec).
- intros addr0 QLo QHi;exact(get_account_high_k input ctxt s0 k en z v addr0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Root GetAt)(proj1 LL)target Kp Ka Spen QHi QLo U P Body ltac:(lia)). }
pose proof(proj2 IS)as Ix0.
assert(Eq:state_frame en=state_frame mid)by reflexivity.
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame h en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory en=memory mid).
apply(proj2(proj2(stack_phrase_catalog_footprint balance_fee h mid ev rec 2%nat None eq_refl
Ms Fr (proj1(proj1(proj1 Live))) Fee Logic.I))).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:preserves_regions h en bs tx msg fence first).
{ apply(regions_frame h mid en _ _ _ _ _ Eq).
apply(regions_stack balance_fee h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr (proj1 IS) Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(proj2 ISe)as Ix.
pose proof(created_key_regions h en bs tx msg fence first target Rec TK)as KeyE.
destruct(created_key_reads en bs tx msg fence first target KeyE (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_setter_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys (reached_trans _ _ _ _ _ _ AtH GetAt) U P Time Sponge Order Ix Ka Kp Kb FieldsE Fr LL Spen ltac:(lia) Body)
as(Iz & LinkedZ & _ & Protected & Pass & Marks & Words).
pose proof(protected_chain en z h root stack ev rec tail l bs tx msg fence first sp N Ien Spen SpLo SpRec Protected Pass Words)as Jz.
exact(conj Jz(proj1(Protected sp Spen))). }
destruct Get as(Lz & High).
assert(Z:metered_stack h z ev rec).
{ apply(metered_fields h en z ev rec (metered_data h mid en ev rec eq_refl Credit) (proj1(proj1 Lz))).
intros i I;unfold gas_cell.
assert(O:w2n(ev+n2w i)%w=w2n ev+i).
{ apply frame_slot_offset;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
change(dimword 64)with 18446744073709551616;destruct I as[->|[->| ->]];lia. }
apply High;rewrite O;lia. }
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as <- <-.
split.
{ eapply(rj_frame fin _ h root stack ev rec tail l bs tx msg fence first N);[reflexivity|].
apply(checked_stack_keep last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 _ eq_refl
(mapped_preserved _ _ _ _ Body Mm) N (rj_frame z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz) Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction. }
refine(metered_data h fin _ ev rec eq_refl _).
pose proof(metered_data h z last ev rec eq_refl Z)as Last.
apply(metered_chain h last fin ev rec Last).
apply(metered_phrase balance_tail last fin ev rec 3 o selfbalance_tail_checked (mapped_preserved _ _ _ _ Body Mm) Fr Gap (proj1 Last) Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.
End Qz27e4.

Module Qz27e5.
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
Import Qz1af8 Qz20c4 Qz1bf7 Qz20a6 Qz20c5 Qz8b7 Qz1afc Qz3 Qz1c1f Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1305 Qz20c6 Qz12bc Qz473 Qz1582 Qz1b51 Qz18 Qz186f Qz1374 Qz2c Qz2ac Qz5d5 Qz10 Qz476 Qz81 Qz165f Qze3 Qz5 Qz1cf9 Qz1e Qzc Qz3c3 Qz1595 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Import Qz20c7 Qz27e4 Qz229a Qz1ebf Qz21be Qz21bc Qz129f Qzdf7 Qzf21 Qzf26 Qz8b1 Qzd4 Qz54.
Theorem self_meter_site input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first cm target aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
transaction_fields_after_record s tx ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
rj_inv s ev rec tail l bs tx msg fence first s ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->len_aligned s ev ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys SiteS TimeSys Order Fields Links N Lim Ptr Tgt Key Live IS Sponge U P Fetch Run Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys SiteS)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Fn:FLOOKUP guest_table selfbalance_name=Some([],(function_body guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body _ _ s t _ _ _ Qz20c6.balance_route Fn (reached_root _ _) Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 71))))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w 71))=(r,z) ->finish_or_error r ->
bank_words s z ev rec /\metered_stack s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 71)) z _ _ _
(fun x=>bank_words s x ev rec /\metered_stack s x ev rec) r Qz20c6.balance_route
Qz20c6.balance_lookup eq_refl Ms _ _ Step Good).
- intros x y Eq (B & C);exact(conj(bank_words_data s x y ev rec Eq B)(metered_data s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N eq_refl Live)as(Xh & Ch & _).
assert(J:rj_inv h ev rec tail l bs tx msg fence first h)by exact(conj Xh(conj Ch(fun _ _=>eq_refl))).
assert(Ix:indexed_stack_state h ev rec bs pl rows n bo arr tx log builder msg fence first)by exact(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl IS).
assert(K:separated_block_account_key bs target \/created_key h bs tx msg fence first target).
{ destruct Key as[A|A];[now left|right].
refine(created_key_regions s h bs tx msg fence first target _ A).
apply(regions_frame s s h _ _ _ _ _ eq_refl);intros owns H;exists owns;auto. }
assert(F:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros;reflexivity. }
pose proof(proj2(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl (conj(proj1 IS) Links)))as L.
destruct(readable_self_metered input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D Sys (reached_trans _ _ _ _ _ _ SiteS Hit) TimeSys Order F L N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time Al)
as((X & _ & Obs) & Meter).
exact(conj(conj(proj1 X)Obs) Meter). }
split;[exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj2(Action z r E G))Run)as((_ & L) & B).
exact(conj L B).
Qed.
End Qz27e5.

Module Qz27e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz20b0 Qz20c4 Qz2092 Qz20a1 Qz20c7 Qz20cb Qz1f4d Qz8b7 Qzd4 Qz1c1f Qz1893 Qz189e Qz188a Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz127b.

Import Qz20cc Qz27e5 Qz20d5 Qz27dd Qz229a Qz21bc Qz21be Qz1ebf Qz1aac Qz133e Qz129f.

Section Boundary.
Context (start head:state 64 HostMemory.HostMemory) (cut:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.

Definition self_target_at (x:state 64 HostMemory.HostMemory):Prop:=
transaction_fields_after_record x tx /\
forall ev,active_child x ev ->exists cm target,
gas_cell x ev 112=panSem.Word cm /\gas_cell x cm 32=panSem.Word target /\
(separated_block_account_key bs target \/created_key x bs tx msg fence first target) /\
(cm=msg \/w2n ev+280<=w2n(cm+n2w 32)%w).

Definition after_self_meter:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut+1 ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
sload_pending(dec_clock x)y j bs tx ->
(forall pc,eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch<>Some(ValWord(n2w 71))) \/
cleanup_step(dec_clock x)y j ->
aligned_at y base /\uncovered_debit x y credit.

Theorem self_meter_boundary input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut+1<clock x ->self_target_at x) ->
after_self_meter ->boundary_meter start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W & Bad)];[apply Other;now right|].
destruct(classical_dec(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71))))as[F71|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as <-;exact No. }
rewrite Fetch in F71;rename F71 into Code.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Path Loop)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full & C) & _) & _ & Joint).
destruct(Targets x Prefix On ltac:(lia))as(Fields & TargetsX).
refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) en Frame Joint)
as(Ix & (child & r & aa & ak & Fr & Small & Gap & St & L) & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(TargetsX ev (proj1(proj1 Live)))as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
assert(Key:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(created_key_regions x en bs tx msg fence first target _ A).
apply(regions_frame x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
assert(F:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame x en tx Fields);intros;unfold gas_cell;now rewrite Mem. }
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit (while_body_run _ _ _ w G Pos Tick)) Inside)as Hit.
rewrite Equal in Caller,M,Sys,U,P.
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
pose proof(eq_trans Fe Code)as Fee.
exact(self_meter_site input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold gas_cell;rewrite Mem;exact Ptr)
ltac:(unfold gas_cell;rewrite Mem;exact Tgt) Key (conj Xa(conj Ca(fun _ _=>eq_refl)))
(conj St Ix) Sponge U P Fee Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End Boundary.
End Qz27e6.

Module Qz27e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz20b0 Qz20c4 Qz2092 Qz20a1 Qz20c7 Qz20cb Qz1f4d Qz8b7 Qzd4 Qz1c1f Qz1893 Qz189e Qz188a Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz127b.

Import Qz20cc Qz27e5 Qz20d5 Qz27dd Qz229a Qz21bc Qz21be Qz1ebf Qz1aac Qz133e Qz129f.

Import Qz27e6 Qz20f8 Qz20c8.
Section Funding.
Context (start head:state 64 HostMemory.HostMemory)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo.

Definition cut_heads (Extra:state 64 HostMemory.HostMemory->Prop) cut:Prop:=
forall z,Qzf46.driver_prefix head z ->enters_loop frame_guard z=true ->cut<clock z ->
Extra z /\self_target_at bs tx msg fence first z /\
sload_head_cache start (state_frame z) bs pl rows n bo arr tx log builder msg fence first.

Definition layout_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->past_meter head cut ->
cut_heads Extra cut /\
(cut_heads Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->after_self_meter start head prev bs tx) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
funded_reads bs pl rows n bo arr tx log builder msg fence first head cut).

Theorem layout_funding_sound Extra lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
layout_funded_steps Extra lower ->
funded_steps start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Steps cut Le Before.
split.
- intro Meter.
assert(Older:Earlier(cut+1)).
{ intros z Pr On High;exact(Before z Pr On ltac:(lia)). }
destruct(Steps (cut+1) ltac:(lia) Older Meter)as(Heads & Next).
split.
+ left;intros x y en u Pr On Run Active Time Site Fetch Call Later.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
exact(proj2(proj2(Heads x Pr On ltac:(lia)))).
+ exact(self_meter_boundary start head cut bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge U P Le Before
(fun z Pr On High=>proj1(proj2(Heads z Pr On High))) (proj1(Next Heads)cut eq_refl Le)).
- intro Meter;destruct(Steps cut Le Before Meter)as(Heads & Next).
exact(proj2(Next Heads)).
Qed.
End Funding.
End Qz27e7.

Module Qz27e8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz2093 Qz2092 Qzfb0 Qz8b1 Qzde Qze77 Qze83 Qz704 Qz188b Qz188f Qz1893 Qzd4 Qz4a.
Open Scope N_scope.

Import Qz2098 Qzf2.




Theorem pop_alignment {F}(s t:state 64 F) base credit ev rec parent prev kind msg:
metered_frame s base credit ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent prev kind msg ->kind<>n2w 0 ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->gas_cell t parent 32=gas_cell s parent 32 ->
aligned_at t base.
Proof.
intros(_ & e & r & A & C & Al & Ch & Kind) E R (Parent & Prev & Tag & _) Nonzero At Rt Keep Same.
unfold active_child in A,E;rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
assert(P0:gas_cell s rec 0=panSem.Word parent)by(unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact Parent).
destruct Ch as[|rec ev p v _ _ _ Gap _ P V L Tail].
- rewrite Kind in Tag;injection Tag as Eq;exfalso;apply Nonzero;symmetry;exact Eq.
- rewrite P0 in P;injection P as <-;rewrite Prev in V;injection V as <-.
exists parent,prev;split;[exact At|split;[exact Rt|split]].
+ exact(len_aligned_keep s t parent L Same).
+ exact(observed_alignment s t base parent prev Gap Tail Kind Keep).
Qed.
End Qz27e8.

Module Qz27e9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1893 Qz188f Qz4a Qz3d1 Qz8b1 Qz1374 Qz4b6 Qz5 Qz3be Qz3b9 Qz3c3 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.

Import Qz27e8 Qz2093 Qz2092 Qzd4 Qzf2 Qz1b6d.

(* A returning child contributes one unit even when its runnable bit is zero.
   This pays for the parent's runnable bit becoming set on return. *)
Theorem pop_meter {F}(s t:state 64 F) child top ev rec tail origin stack base n:
nested_frames origin stack ((ev,rec)::tail) ->
current_chain s child top ((ev,rec)::tail) ->metered_frame s base n ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->gas_cell t ev 32=gas_cell s ev 32 ->
spendable t ev<=spendable s ev+spendable s child ->
aligned_at t base /\uncovered_debit s t n.
Proof.
intros Nest (Es & Rs & Stack) Meter Et Rt Obs Len Drop.
assert(Links:exists kind msg,frame_link s top ev rec kind msg /\kind<>n2w 0 /\
spill_chain s ev rec ((ev,rec)::tail)).
{ inversion Stack;subst.
match goal with H:spill_chain s ?p ?r ((ev,rec)::tail) |- _ =>
destruct(Qz1b6d.spill_head s p r _ H)as(rest & E);injection E as A B C;subst
end.
do 2 eexists;split;[eassumption|split;assumption]. }
destruct Links as(kind & msg & Link & Nonzero & Spill).
split;[exact(pop_alignment s t base n child top ev rec kind msg Meter Es Rs Link Nonzero Et Rt Obs Len)|].
intros _ _ _ _ _.
destruct(nested_frame_geometry _ _ _ Nest)as((_ & Gap & _) & _).
assert(High:chain_footprint tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ Old)as(G & _);exact(parent_cells_above parent prev older (w2n ev+280) G ltac:(lia))end. }
assert(Same:chain_weight t tail=chain_weight s tail).
{ apply(total_footprint s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ Nest)) Obs)as End.
assert(N:n=chain_weight s ((child,top)::(ev,rec)::tail)).
{ apply(potential_determined s);[exact(proj1 Meter)|exists child,top,((child,top)::(ev,rec)::tail);auto 8]. }
assert(P:gas_potential t(chain_weight t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
exists(chain_weight t((ev,rec)::tail));split;[exact P|].
rewrite N.
change(spendable t ev+1+runnable_bit t ev rec+chain_weight t tail<=
spendable s child+1+runnable_bit s child top+(spendable s ev+1+runnable_bit s ev rec+chain_weight s tail)).
assert(Bit:runnable_bit t ev rec<=1)by(unfold runnable_bit;destruct(_ && _)%bool;lia).
lia.
Qed.
End Qz27e9.

Module Qz27ea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1893 Qz188f Qz4a Qz3d1 Qz8b1 Qz1374 Qz4b6 Qz5 Qz3be Qz3b9 Qz3c3 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.

Import Qz27e8 Qz2093 Qz2092 Qzd4 Qzf2 Qz1b6d.

Import Qz27e9 Qz184b Qz1f4d Qzde Qz4f Qz188a Qz188b Qze93.

Lemma epilogue_pop_meter {F}(start s en t:state 64 F) child top ev rec tail base n:
banked_buffer_head start s ->current_chain s child top ((ev,rec)::tail) ->
metered_frame s base n ->epilogue_protected s en ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal en t ev rec ->gas_cell t ev 32=gas_cell en ev 32 ->
spendable t ev<=spendable en ev+spendable en child ->
aligned_at t base /\uncovered_debit s t n.
Proof.
intros(c & r & frames & root & stack & Live & Nest & Ch & _) Current Meter (High & _) Et Rt Watch Len Paid.
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold active_child in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(chain_determined s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(proj1(nested_frame_geometry _ _ _ Nest)))as Child.
pose proof(proj1 Child)as Start.
inversion Nest;subst.
match goal with Old:nested_frames _ _ ((ev,rec)::tail) |- _ =>
pose proof Old as Parents end.
destruct(nested_frame_geometry _ _ _ Parents)as((Parent & Gap & _) & _).
pose proof(proj1 Parent)as Lo;pose proof(proj1(proj2 Parent))as Hi.
change scratchEnd with 2965299200 in Hi.
change(w2n heap_limit)with scratchStart in High.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:forall p,frame_record p ->forall i,i<=192 ->gas_cell en p i=gas_cell s p i).
{ intros p (A & B & _) i I;change scratchEnd with 2965299200 in B.
unfold gas_cell;apply High;rewrite frame_slot_offset by lia;lia. }
assert(Spend:forall p,frame_record p ->spendable en p=spendable s p).
{ intros p Fp;unfold spendable,cell_nat;rewrite (Cells p Fp 64 ltac:(lia)),(Cells p Fp 192 ltac:(lia));reflexivity. }
refine(pop_meter s t _ _ _ _ _ _ _ base n Parents Current Meter Et Rt _ _ _).
- intros a (Obs & Diff);rewrite(Watch a(conj Obs Diff));apply High.
destruct Obs as[(i & I & ->)|Above];[rewrite frame_slot_offset by lia|];lia.
- rewrite Len;apply Cells;[exact Parent|lia].
- rewrite (Spend ev Parent),(Spend _ Child) in Paid;exact Paid.
Qed.
End Qz27ea.

Module Qz27eb.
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

Import Qz182f Qz253d Qz22e5 Qz107e Qzd4 Qz46c Qz17c Qz2ec Qz2ee Qz3c8 Qz1893 Qz188b Qz4a Qz2c2 Qz8b1 Qz18 Qz15af Qze93 Qz54 Qz55 Qz1576 Qz1828 Qz5 Qze63 Qz8f.
Import Qzde Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz253f Qz3b9 Qz3c3 Qz3d2 Qz3c4 Qz149 Qzed Qz63 Qz1 Qz3.
Lemma exception_slot_credit {F}(x z:state 64 F) ev rec err rv:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->empty_word x ->
has_word x(strlit "err")err ->evaluate(function_body guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur (empty & Empty) Arg Body.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell x ev 64)as[reg]eqn:R;destruct(gas_cell x ev 192)as[spill]eqn:S;destruct(gas_cell x ev 184)as[spent]eqn:P.
pose proof(frame_slot_read x ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R)as Left.
pose proof(frame_slot_read x ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,cell_nat;rewrite R,S.
exact(handler_spendable_bound x z ev rec empty err reg spill spent rv (proj1 M) Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.


Lemma caught_meter (s t:S) p r:
mapped s ->startup_stack t p r ->frame_record p ->w2n r+104<=w2n p ->
evaluate(child_catch,s)=(None,t) ->
gas_cell t p 32=gas_cell s p 32 /\spendable t p<=spendable s p.
Proof.
intros Ms (Ev & Cur & (ew & Empty) & _) Fr Gap Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en p)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
split.
- destruct(exception_frame_keys en u p r err rv [] eq_refl Ms E A C Fr Gap eq_refl Body)as(_ & High).
unfold gas_cell;apply High;split.
+ intros i I Eq;apply offset_equal in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in *;lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(exception_slot_credit en u p r err rv Ms Fr Gap A C E eq_refl Body).
Qed.

Import Qz27ea Qz184b Qz1f4d Qz2092 Qz2093 Qz3d1.

Theorem saved_pop_meter (start s en z t:S) child top p r tail base n bs tx msg fence first:
banked_buffer_head start s ->current_chain s child top ((p,r)::tail) ->
metered_frame s base n ->epilogue_protected s en ->
w2n msg+176<=scratchStart ->mapped z ->driver_stack_placed t ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
saved_exit en z p r bs tx msg fence first ->
gas_cell z p 32=gas_cell en p 32 ->spendable z p<=spendable en p+spendable en child ->
aligned_at t base /\uncovered_debit s t n.
Proof.
intros Bank Current Meter Protection Low M St End Exit Len Paid.
destruct(saved_exit_suffix en z t p r bs tx msg fence first Low M St End Exit)as((Live & Obs & _) & _).
pose proof Live as(A & C & _).
assert(Tail:gas_cell t p 32=gas_cell z p 32 /\spendable t p<=spendable z p).
{ change(gas_cell(state_frame t)p 32=gas_cell(state_frame z)p 32 /\
spendable(state_frame t)p<=spendable(state_frame z)p).
destruct End as[Eq|(h & u & H & Run & U)];[rewrite Eq;split;reflexivity|].
destruct St as(v & b & Fr & _ & Gap & V & B & _);unfold active_child in V,A.
rewrite A in V;injection V as <-;rewrite C in B;injection B as <-.
assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(L:startup_stack u p r)by(change(startup_stack(state_frame u)p r);now rewrite <-U).
rewrite U,<-H;exact(caught_meter h u p r Mh L Fr Gap Run). }
exact(epilogue_pop_meter start s en t child top p r tail base n Bank Current Meter Protection A C Obs
(eq_trans(proj1 Tail)Len)(N.le_trans _ _ _ (proj2 Tail) Paid)).
Qed.
End Qz27eb.

Module Qz27ec.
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

Import Qz2093 Qz27eb Qz2512 Qz1736 Qz2092 Qz182c Qz184b Qz253f Qz21f7 Qz1f4d Qzd4 Qz46c Qz1899 Qz325 Qz1bc Qz1b9 Qz1b3 Qz1b4 Qzd52 Qzf Qz18 Qz1374 Qz15af Qz81 Qz54 Qz5 Qz3c3.
Import Qz464.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem cleanup_meter (x y:S) base credit j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->banked_buffer_head start y ->metered_frame x base credit ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz325.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
saved_exit en z p r bs tx msg fence first /\gas_cell z p 32=gas_cell en p 32 /\
spendable z p<=spendable en p+spendable en child) ->
aligned_at y base /\uncovered_debit x y credit.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Next Meter Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(St:driver_stack_placed y).
{ destruct Next as(c & d & rest & rt & st & V & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exists c,d;exact(conj Fr(conj(executing_stack_floor y c d V)(conj Gap(proj1 V)))). }
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Exit & Len & Pay).
exact(saved_pop_meter start x en z y child rec p r tail base credit bs tx msg fence first Bank (proj1 Parent)
Meter Protection Small (mapped_preserved _ _ _ _ Call Me) St (or_introl(eq_trans End Back)) Exit Len Pay).
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_intror(ex_intro _ exn eq_refl)))as(Exit & Len & Pay).
refine(saved_pop_meter start x en z y child rec p r tail base credit bs tx msg fence first Bank (proj1 Parent)
Meter Protection Small (mapped_preserved _ _ _ _ Call Me) St _ Exit Len Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz27ec.

Module Qz27ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz20b0 Qz20c4 Qz2092 Qz20a1 Qz20c7 Qz20cb Qz1f4d Qz8b7 Qzd4 Qz1c1f Qz1893 Qz189e Qz188a Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz127b.
Import Qz2273 Qz3c9 Qz4a Qz188f Qz188b Qz1881 Qzde.
Lemma sstore_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1e.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached Qz1e.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
en=frame_call_state(before_selection(dec_clock s))pc ->
(active_child u ev /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\
spendable u ev<=spendable en ev) /\
(forall watch,sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
handler_outside ev rec watch ->memory u watch=memory en watch)) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct(frame_iteration_split(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
pose proof(reached_iteration_dispatch _ _ (dec_clock s)t j pc (proj1 Ms)(reached_root _ _) Run Work NC Pc)as LocalSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest (conj E(conj R Spill)) Live Aligned Fetch Call eq_refl)as((Eu & Ru & Pay) & Watch).
assert(Et:active_child t ev)by(unfold active_child;now rewrite(f_equal (@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))
by(now rewrite(f_equal (@globals 64 _)End:globals t=globals u)).
assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Live))as(e & r & V & K & _ & Low & _).
rewrite R in K;injection K as <-;exact Low. }
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:observed_equal s t ev rec).
{ intros a (A & D);rewrite(f_equal (@memory 64 _)End:memory t=memory u).
assert(Band:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct A as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;
rewrite frame_slot_offset in Band by lia;lia. }
split.
- refine(stationary_alignment s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(len_aligned_keep s t ev Aligned);rewrite(f_equal (@memory 64 _)End:memory t=memory u).
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(apply frame_slot_offset;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]];
intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !frame_slot_offset in Eq by lia;lia.
- intros _ _ _ _ _.
destruct(runnable_or_cleanup(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(nested_credit s t ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) _ (proj1 Meter)).
change(spendable(state_frame t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Qz27ed.

Module Qz27ee.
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
Import Qz47f Qz1f0e Qz1c32 Qz3 Qz1 Qz184e Qz1a9 Qzde Qzd52 Qz473 Qz18 Qz2c Qz10 Qze93 Qz81 Qz54 Qz55 Qz165f Qz5 Qz1c5c Qzc.
Import Qzc08.
Import Qz2ee Qz3c9 Qz1aff Qze63.
Import Qz8b1 Qzd4 Qz3c4 Qz3d2 Qz3b9 Qz3c3 Qz149 Qz63 Qzed.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Lemma sstore_route:exists n,dispatch_route(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP guest_table(strlit "op_sstore")=Some([], (function_body guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma exception_stack_credit {F}(x z:state 64 F) ev rec err rv:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack x ev rec ->
has_word x(strlit "err")err ->evaluate(function_body guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap (Ev & Cur & (empty & Empty) & _) Arg Body.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell x ev 64)as[reg]eqn:R;destruct(gas_cell x ev 192)as[spill]eqn:S;destruct(gas_cell x ev 184)as[spent]eqn:P.
pose proof(frame_slot_read x ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R)as Left.
pose proof(frame_slot_read x ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,cell_nat;rewrite R,S.
exact(handler_spendable_bound x z ev rec empty err reg spill spent rv (proj1 M) Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.

Lemma sstore_meter_call {F} main(start a out:state 64 F)ev rec:
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body guestFn_op_sstore)h ->
state_frame h=state_frame a ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\spendable y ev<=spendable h ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->
active_child out ev /\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\
spendable out ev<=spendable a ev.
Proof.
intros Site Fetch M Fe Gap Body Call.
set(en_d:=dispatch_entry a(n2w 85)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,state_frame y=state_frame x ->
startup_stack x ev rec /\spendable x ev<=spendable a ev ->
startup_stack y ev rec /\spendable y ev<=spendable a ev).
{ intros x y SF (St & Mem);split;[exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St)|].
unfold spendable,cell_nat,gas_cell;now rewrite(f_equal (@memory 64 _) SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\spendable z ev<=spendable a ev).
2:{ destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as((V & R & _) & B);exact(conj V(conj R B)).
- destruct(Transfer z _ Run eq_refl)as(Stack & Az).
pose proof(mapped_preserved _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Stack as(Ev & Cur & Empty & _).
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity)
Mz Empty Ev Cur Fe Gap Arg Act)as(Keys & _).
split;[unfold active_child;rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Ev|].
split;[rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Cur|].
change(spendable(state_frame out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _ (exception_stack_credit entry u ev rec err v Mz Fe Gap Stack Arg Act) Az). }
intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);change(startup_stack y ev rec /\spendable y ev<=spendable(state_frame en_d)ev);rewrite <-Eq;exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);change(startup_stack y ev rec /\spendable y ev<=spendable(state_frame en_d)ev);rewrite <-Eq;exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End Qz27ee.

Module Qz27ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz2142 Qz2144 Qz2162 Qz2273 Qz2163 Qz105f Qz3 Qzde Qz50 Qz2c8 Qz473 Qz477 Qz1715 Qz18 Qz186f Qz2ac Qz123e Qze93 Qz31e Qz81 Qz54 Qz55 Qz1483 Qz5 Qz1010.
Import Qz2143 Qz229e Qz12c5.
Import Qz4a Qz24c2 Qz1bf6 Qz3b9 Qz3c3 Qzd4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_leaf_credit_word {F}(h x z:state 64 F) ev q r watch:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
sstore_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->watch<>(ev+n2w 96)%w ->memory z watch=memory x watch.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz55.read_only Qz54.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.

Theorem sstore_meter_flow {F}(h t:state 64 F) ev rec r lower sp:
scratch_value sp(globals h) ->
mapped h ->frame_record ev ->
(forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->scratch_value sp(globals x) ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec /\memory z watch=memory x watch) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec /\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Write Init Run Good Time.
set(P:=fun x:state 64 F=>scratch_value sp(globals x) /\startup_stack x ev rec /\spendable x ev<=spendable h ev).
enough(P t)by exact(proj2 H).
refine(mapped_lexical_check opcode h P sstore_leaf sstore_calls M _ _ _ sstore_checked r t (conj Ptr(conj Init (N.le_refl _))) Run _).
- intros x y Mx Eq D B (Sx & St & Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(startup_stack_data x y ev rec Eq St)|unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L (Sx & Px & Old) Body Flow.
split;[rewrite(proj1(sstore_leaf_heap h x z ev q o (proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(sstore_leaf_stack h x z ev rec q o (proj1 M)(proj1 Px)Fr Check L Body Flow Px)|].
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply(sstore_leaf_credit_word h x z ev q o _ (proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !frame_slot_offset in E by lia;lia. }
rewrite(spendable_fields x z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L (Sx & Px & Old) En Body Flow.
unfold P.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(startup_stack_data x z ev rec Eq Px)|unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory z=memory x)].
+ split;[rewrite(proj1(sstore_frame_call x z ev f args body ls rt o Mx Fr (proj1 Px) Gas En Body Flow));exact Sx|].
split;[|exact(N.le_trans _ _ _ (sstore_frame_meter x z ev rec site f args body ls rt o Mx Fr Px Gas Here En Body Flow) Old)].
exact(sstore_frame_stack x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(write_scratch x z sp f args body ls rt v Mx W Sx En Body)|].
assert(Keep:forall i,i=64 \/i=192 ->startup_stack z ev rec /\gas_cell z ev i=gas_cell x ev i).
{ intros i I;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
exact(Write (ev+n2w i)%w ltac:(lia) ltac:(lia) site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)). }
destruct(Keep 64 ltac:(auto))as(Stack & Reg);split;[exact Stack|].
rewrite(spendable_fields x z ev Reg (proj2(Keep 192 ltac:(auto))));exact Old.
- destruct r;exact Good || contradiction.
Qed.
End Qz27ef.

Module Qz27f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2162 Qz2273 Qz2164 Qz27ef Qz3b9 Qz3c3 Qz1c24 Qzd4 Qz3 Qz1531 Qz4a Qzde Qz11ff Qz473 Qz18 Qz9d Qze93 Qz31e Qz81 Qz5 Qz1010 Qz8f2 Qz6ac.
Import Qz12c5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).


Theorem sstore_meter_tables {F}(h t:state 64 F) ev rec r lower kb bs sp:
scratch_value sp(globals h) ->
mapped h ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->scratch_value sp(globals x) ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec /\memory z watch=memory x watch) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec /\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Key Fit Room Sk Write Init Run Good Time.
refine(sstore_meter_flow h t ev rec r lower sp Ptr M Fr _ Init Run Good Time).
intros watch High Level site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(block_key_address bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) \/ startup_stack z ev rec /\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C (Sk site x L) NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write watch High Level site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(sstore_stack_cells_keep x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold gas_cell;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qz27f0.

Module Qz27f1.
Import Qz1ef8 Qze2e.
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
Import Qz2145 Qz1f1a Qz1f0d Qz1c13 Qz21de Qz1f12 Qz2573 Qz229a Qz2576 Qz256f Qz1f38 Qz22a2 Qz227b Qz1bf4 Qz1f11 Qz20f7 Qz2109 Qz182c Qz22ec Qz24a2 Qz24a5 Qz24a4 Qz2494 Qz182f Qz184b Qz1f31 Qz212c Qz212d Qz2273 Qz228a Qz215b Qz2134 Qz1f21 Qz22a0 Qz1c32 Qz1f1e Qz1f20 Qz1c46 Qz1c10 Qz1861 Qz1c11 Qz1f24 Qz1f3a Qz1c0f Qz210a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz1385 Qz1 Qz150 Qz138d Qz3c9 Qz16a Qz1388 Qz138b Qz1531 Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz8b1 Qz1aac Qz11ff Qzd52 Qz138f Qz1f22 Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qze93 Qze1 Qz8c7 Qz31e Qz81 Qz8b8 Qz11c8 Qz129a Qz54 Qz55 Qz12c5 Qze3 Qz138e Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1530 Qz1631 Qz8f Qz14fd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qz8b1 Qz27ee Qz27f0 Qz3c3 Qz2577.

Theorem created_sstore_credit input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
created_key s bs tx msg fence first target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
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
refine(sstore_meter_call main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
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
as(hq & item & Pq & Sq & Rq & Wq & Q).
assert(BlockKey:readable_block h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q)))))).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
refine(sstore_meter_tables h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(readable_sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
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
End Qz27f1.

Module Qz27f2.
Import Qz1ef8 Qze2e.
Import Qz8e9 Qz927.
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
Import Qz47f Qz2145 Qz1f0d Qz1c13 Qz21de Qz1f38 Qz228b Qz227b Qz228c Qz1bf4 Qz1f11 Qz20f7 Qz2109 Qz2278 Qz182c Qz184b Qz2291 Qz229d Qz1f31 Qz212c Qz212d Qz2273 Qz228a Qz2133 Qz215b Qz211c Qz2134 Qz1f21 Qz22a0 Qz22a1 Qz1c32 Qz1f1e Qz1c10 Qz1f3a Qz210a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz1 Qz138d Qz2ee Qz3c9 Qz1388 Qz138b Qz1531 Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz8b1 Qz1aac Qz11ff Qzd52 Qz138f Qz473 Qzf21 Qz18 Qz2c Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz10 Qze93 Qze1 Qz8c7 Qz81 Qz8b8 Qz11c8 Qz129a Qz54 Qz55 Qz165f Qze3 Qz138e Qz5 Qz1c5c Qz1010 Qz1e Qzc Qz8f2 Qz6ac Qze63 Qz1631 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Qz8b1 Qz27ee Qz27f0 Qz3c3 Qz22a2.

Theorem located_sstore_credit input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(w2n target+27<=w2n bs+80 \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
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
refine(sstore_meter_call main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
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
refine(sstore_meter_tables h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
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
End Qz27f2.

Module Qz27f3.
Import Qze2e.
Import Qz8e9 Qz927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz20b0 Qz20c4 Qz2092 Qz20a1 Qz20c7 Qz20cb Qz1f4d Qz8b7 Qzd4 Qz1c1f Qz1893 Qz189e Qz188a Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz127b.

Import Qz20cc Qz27e5 Qz20d5 Qz27dd Qz229a Qz21bc Qz21be Qz1ebf Qz1aac Qz133e Qz129f.

Import Qz27e6 Qz27ed Qz1f39 Qz21a8 Qz182c Qz184b Qz1f3a Qz21de Qz227b Qz27f1 Qz2577 Qz27f2 Qz22a2 Qz2273 Qz3c9 Qz138d Qz4a Qzde Qz1bf4 Qz1631 Qz8f2 Qzd52 Qzf21 Qz129a Qz450.
Section Boundary.
Context (start head:state 64 HostMemory.HostMemory) (cut:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.


Definition store_head_at (x:state 64 HostMemory.HostMemory):Prop:=
remaining_links x tx /\
(exists cell dir floor packet stop,
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
w2n log<=floor) /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.

Definition after_store_meter:Prop:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut+1 ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
sload_pending(dec_clock x)y j bs tx ->
(forall pc,eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch<>Some(ValWord(n2w 71))) \/
cleanup_step(dec_clock x)y j ->
( (forall pc,eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch<>Some(ValWord(n2w 85))) \/
cleanup_step(dec_clock x)y j) ->
aligned_at y base /\uncovered_debit x y credit.

Theorem store_meter_boundary input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->
input_nibble_order start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo (cut+1) ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut+1<clock x ->self_target_at bs tx msg fence first x /\store_head_at x) ->
after_store_meter ->after_self_meter start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W & Bad)];[apply Other;now right|].
destruct(classical_dec(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 85))))as[F85|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as <-;exact No. }
rewrite Fetch in F85;rename F85 into Code.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Path Loop)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_ & _ & Joint).
destruct(Targets x Prefix On ltac:(lia))as((_ & TargetsX) & Marks & (cell & dir & floor & packet & stop & Gx & Low) & kb & Kpl & KeyX & Layout).
refine(sstore_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call _.
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) en Frame Joint)
as(Ix & (child & r & aa & ak & Fr & Small & Gap & St & L) & _).
pose proof(proj1 Live)as(E & R & _).
unfold active_child in E.
pose proof St as(E' & R' & _).
rewrite <-(f_equal (@globals 64 _) Frame:globals en=globals x) in E,R;unfold active_child in E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(TargetsX ev (proj1(proj1 Live)))as(cm & target & Ptr & Tgt & TK & Place).
assert(Safe:target_slot_safe ev cm kb).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;change(w2n hp<=scratchStart)in Hi.
destruct Place as[->|High];unfold target_slot_safe;[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia)|];lia. }
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
assert(Key:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(created_key_regions x en bs tx msg fence first target _ A).
apply(regions_frame x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit (while_body_run _ _ _ w G Pos Tick)) Inside)as Hit.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Frame Gx)as Ge.
pose proof(proj2(call_records_frame x en tx msg Frame)Marks)as Me.
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Frame Layout)
as(ws & cache & items & Work0 & PW & Placed & Location & Init & Sep & Rows).
assert(Align:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
rewrite <-(f_equal (@globals 64 _) Frame:globals en=globals x)in KeyX.
unfold gas_cell in Ptr,Tgt;rewrite <-Mem in Ptr,Tgt.
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
pose proof(eq_trans Fe Code)as Fee.
rewrite Equal in M,Sys,U,P,Nib,Work0.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct Key as[Position|Position];split.
- exact(located_sstore_credit input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(located_sstore_word input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
- exact(created_sstore_credit input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(created_sstore_word input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
Qed.
End Boundary.
End Qz27f3.

Module Qz27f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz20b0 Qz20c4 Qz2092 Qz20a1 Qz20c7 Qz20cb Qz1f4d Qz8b7 Qzd4 Qz1c1f Qz1893 Qz189e Qz188a Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz127b.

Import Qz20cc Qz27e5 Qz20d5 Qz27dd Qz229a Qz21bc Qz21be Qz1ebf Qz1aac Qz133e Qz129f.

Import Qz27e6 Qz20f8 Qz20c8.
Import Qz27f3 Qz27e7 Qz1631 Qz8f2 Qzd52.
Section Funding.
Context (start head:state 64 HostMemory.HostMemory)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo.

Definition store_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->after_store_meter start head prev bs tx) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
funded_reads bs pl rows n bo arr tx log builder msg fence first head cut).

Theorem store_funding_sound (Extra:state 64 HostMemory.HostMemory->Prop) lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->
input_nibble_order start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall z,Extra z ->store_head_at start head bs pl rows n bo arr tx log buf address msg fence first lo z) ->
store_funded_steps Extra lower ->
funded_steps start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Extract Steps.
refine(layout_funding_sound start head bs pl rows n bo arr tx log buf address msg fence first lo
Extra lower input ctxt s0 k sys D Equal M Sys Path TimeSys ltac:(lia) U P _).
intros cut Le Prev Past.
destruct(Steps cut Le Prev Past)as(Heads & Next).
split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter & Rest);split;[|exact Rest].
intros prev Eq Bound;subst cut.
refine(store_meter_boundary start head prev bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Bound Prev _
(Meter prev eq_refl Bound)).
intros x Pr On Time;destruct(Heads x Pr On Time)as(X & T & _).
exact(conj T(Extract x X)).
Qed.
End Funding.
End Qz27f4.

Module Qz27f5.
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

Import Qz2093 Qz27eb Qz2512 Qz1736 Qz2092 Qz182c Qz184b Qz253f Qz21f7 Qz1f4d Qzd4 Qz46c Qz1899 Qz325 Qz1bc Qz1b9 Qz1b3 Qz1b4 Qzd52 Qzf Qz18 Qz1374 Qz15af Qz81 Qz54 Qz5 Qz3c3.
Import Qz464.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz27ec Qz27f3 Qz27dd Qz205f Qz21ad Qz20d5 Qz20cb Qz27d3 Qz20b0 Qzf46 Qz2e5 Qzc Qz10 Qz1b0 Qz8c Qz1a9 Qz2c Qz63 Qz8b1 Qz15af Qz15ac.
Import ListNotations.
Import Qz27f4 Qz27e7 Qz20f8 Qz8b7 Qz189a Qze3.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).


Definition finish_credit_at (x:S):Prop:=
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz325.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
saved_exit en z p r bs tx msg fence first /\gas_cell z p 32=gas_cell en p 32 /\
spendable z p<=spendable en p+spendable en child).

Definition last_writer_bytes:list N:=[240;241;242;244;245;250;255].

Definition final_meter_cases cut:Prop:=
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
metered_head x ->cleanup_step(dec_clock x)y j ->finish_credit_at x) /\
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~early_dispatch_exit(dec_clock x)b ->~short_stack_at(dec_clock x)b ->List.In(w2n b)last_writer_bytes ->
aligned_at y base /\uncovered_debit x y credit).

Theorem cleanup_cut cut:
w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) (cut+1) ->
funded_packet_steps start head (cut+1) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut+1<clock x ->
mapped x /\G x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)) ->
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
metered_head x ->cleanup_step(dec_clock x)y j ->finish_credit_at x) ->
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~early_dispatch_exit(dec_clock x)b ->~short_stack_at(dec_clock x)b ->List.In(w2n b)last_writer_bytes ->
aligned_at y base /\uncovered_debit x y credit) ->
after_store_meter start head cut bs tx.
Proof.
intros Fit Small Before After Low Addr Earlier Pack Heads Finish Writers x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf NoStore.
destruct Pending as[Clean|(NC & pc & b & Pc & Fetch & NE & NS & Bytes & _)].
- destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Earlier x Pr On ltac:(lia))as(Sep & _).
assert(Paid:metered_head x)by(exists base,credit;auto).
pose proof(proj2(Pack x y j Pr On Run Next Time Paid
(separated_tick start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x Sep)
Bank Work (or_introl Clean)(fun H=>proj1 H Clean)(fun H=>proj1 H Clean)))as By.
destruct(Heads x Pr On ltac:(lia))as(M & Gx & (_ & Active) & _).
assert(L:Live x).
{ destruct Bank as(ev & rec & tail & root & stack & ((E & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
exact(cleanup_meter start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x y base credit j M Gx L Fit Small Before After Low Addr Bank By Meter Run Next Clean
(Finish x y j Pr On Run Next Time Paid Clean)).
- refine(Writers x y j Pr On Run Next Time Bank Arena base credit Meter Cap Work NC pc b Pc Fetch NE NS _).
destruct NoSelf as[Self|C];[|contradiction].
destruct NoStore as[Store|C];[|contradiction].
destruct Bytes as[A|[A|Rest]];[exfalso;apply(Self pc Pc)|exfalso;apply(Store pc Pc)|exact Rest];
rewrite Fetch;unfold w2w;now rewrite <-A.
Qed.
Definition cleanup_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->final_meter_cases prev) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
funded_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).


Theorem cleanup_funding_sound (Extra:S->Prop) lower:
w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
(forall x,Qzf46.driver_prefix head x ->Extra x ->
mapped x /\G x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)) ->
cleanup_funded_steps Extra lower ->
store_funded_steps start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Extra lower.
Proof.
intros Fit Small Before After Low Addr Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter & Pack & Read);split;[|exact(conj Pack Read)].
intros prev Eq Bound;subst cut.
destruct(Meter prev eq_refl Bound)as(Finish & Writers).
refine(cleanup_cut prev Fit Small Before After Low Addr Earlier Pack _ Finish Writers).
intros x Pr On Time;exact(Extract x Pr (proj1(Heads x Pr On Time))).
Qed.
End Cleanup.
End Qz27f5.

Module Qz27f6.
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
Import Qz1cfc Qz24da Qz27df Qz21f9 Qz181e Qz24d7 Qz2587 Qz22eb Qz1f47 Qz1f39 Qz1f3a Qz8b7 Qzd4 Qz3 Qz1893 Qz44f Qz1a9 Qz4a Qz8b1 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz5 Qz1e Qz3c3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Theorem destruct_dispatch_meter input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\
gas_cell t ev 32=gas_cell s ev 32 /\observed_equal s t ev rec.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
pose proof(destruct_body_credit input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log)as Pay.
pose proof(proj1(proj1(proj1(proj1(proj2 B)))))as St.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- refine(simple2_credit_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec St Site Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(state_frame s)ev);rewrite <-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+ refine(proj2(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec (ev+n2w 32)%w St Site Fetch Ms Fr Gap _ _ Run)).
* pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
* intros h y r Hit Eq Eval Good.
change(reached main start (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(gas_cell y ev 32=gas_cell(state_frame s)ev 32);rewrite <-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+ destruct(readable_destruct_reserved input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_ & _ & _ & Saved).
destruct(readable_destruct_message_records input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_ & _ & _ & High).
intros p ([(i & I & ->)|Hi] & Diff).
* apply Saved;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
* exact(High p Hi).
Qed.
End Qz27f6.

Module Qz27f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz2092 Qz20a1 Qz1f4d Qzd4 Qz1893 Qz188a Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz127b Qzf Qz18 Qz186f Qz1374 Qz2e5 Qz2c Qz2ac Qz10 Qz1afa Qz81 Qz54 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Lemma destruct_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1e.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached Qz1e.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
(active_child u ev /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\
spendable u ev<=spendable en ev) /\
gas_cell u ev 32=gas_cell en ev 32 /\observed_equal en u ev rec) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct(frame_iteration_split(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
pose proof(reached_iteration_dispatch _ _ (dec_clock s)t j pc (proj1 Ms)(reached_root _ _) Run Work NC Pc)as LocalSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest (conj E(conj R Spill)) Live Aligned Fetch Call)as((Eu & Ru & Pay) & Len & Watch).
assert(Et:active_child t ev)by(unfold active_child;now rewrite(f_equal (@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))
by(now rewrite(f_equal (@globals 64 _)End:globals t=globals u)).
assert(Obs:observed_equal s t ev rec).
{ intros a H;rewrite(f_equal (@memory 64 _)End:memory t=memory u);exact(Watch a H). }
split.
- refine(stationary_alignment s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(len_aligned_keep s t ev Aligned);rewrite(f_equal (@memory 64 _)End:memory t=memory u).
exact Len.
- intros _ _ _ _ _.
destruct(runnable_or_cleanup(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(nested_credit s t ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) _ (proj1 Meter)).
change(spendable(state_frame t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Qz27f7.

Module Qz27f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz184b Qz1f4d Qz3d1 Qz8b1 Qz1374 Qz4b6 Qz3d2 Qz5 Qz3be Qz3b9 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.

Lemma epilogue_chain {F}(start s en:state 64 F) child top tail:
banked_buffer_head start s ->current_chain s child top tail ->
scratchStart<=w2n top ->epilogue_protected s en ->
current_chain en child top tail /\separated_records child top tail.
Proof.
intros(c & r & frames & root & stack & Live & Nest & Ch & _) Current Lo (High & Keys & _).
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold active_child in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(chain_determined s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(nested_frame_geometry _ _ _ Nest))as Geo.
split;[|exact Geo].
destruct Current as(Act & Cur & Old).
split;[rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|]].
change(w2n heap_limit)with scratchStart in High.
refine(transport_spill_chain s en _ _ _ _ Old _ High).
intros f I;exact(proj2(parent_cells_above _ _ _ _ Geo Lo f I)).
Qed.
End Qz27f8.

Module Qz27f9.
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
Import Qz48b Qzd4 Qz3 Qz1 Qz4a Qzde Qz8b1 Qz18 Qz48c Qz5 Qz3b9 Qz3c3 Qz3c7 Qz68.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Lemma conditional_refund_meter {F}(s t:state 64 F) ev:
mapped s ->frame_record ev ->active_child s ev ->evaluate(refund_if_charged,s)=(None,t) ->
spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn [refund_if_charged evaluate_body] in Run.
destruct(eval s _) as [[[w]|v|k i]|];try discriminate Run.
destruct(negb _) eqn:B in Run.
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;reflexivity. }
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One))) by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (panLang.Const(n2w 183600)) (n2w 183600) _ Fn eq_refl Run)as(r & z & Body & ->).
set(en:=unary_entry s (strlit "amount")(n2w 183600))in *.
destruct(gas_cell en ev 64)as[reg]eqn:R;destruct(gas_cell en ev 72)as[bank]eqn:K;destruct(gas_cell en ev 192)as[spill]eqn:S.
exact(refund_cannot_mint_credit en z ev reg bank spill (n2w 183600) r (proj1 M) Ev eq_refl
(frame_gas_slot_access en ev M Fr)(conj R(conj K S)) Body).
Qed.

Lemma failed_repayment_meter {F}(s t u:state 64 F) parent child:
mapped s ->frame_record parent ->active_child s parent ->has_word s(strlit "child")child ->
w2n child+280<=w2n parent ->evaluate(child_merge_call,s)=(None,t) ->
evaluate(refund_if_charged,t)=(None,u) ->spendable u parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Ev Kid Gap E Refund.
pose proof(mapped_preserved _ _ _ _ E M)as Mt.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fn:FLOOKUP(code s)(strlit "incorporate_child_on_error")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_error,One))) by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (Var Local(strlit "child")) child _ Fn Kid E) as(r & z & B & ->).
set(en:=unary_entry s(strlit "child")child) in *.
assert(K:has_word en(strlit "child")child)by reflexivity.
destruct(child_return_cells en z parent child r Ev K Sep B)as(Gl & Add & Keep).
assert(Ez:active_child z parent)by(unfold active_child;rewrite Gl;exact Ev).
refine(N.le_trans _ _ _ (conditional_refund_meter (set_locals(locals s)z) u parent Mt Fr Ez Refund) _).
change(spendable z parent<=spendable en parent+spendable en child).
destruct(Add 64 (or_introl eq_refl)) as(p & c & P & C & T).
assert(S:cell_nat z parent 192=cell_nat en parent 192).
{ unfold cell_nat,gas_cell;rewrite Keep;[reflexivity|intros i I];intro Eq;apply(proj1(Qz68.offset_equal parent 192 i ltac:(vm_compute;reflexivity) ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity))) in Eq;destruct I as[<-|[<-|[<-|[]]]];discriminate Eq. }
unfold spendable;rewrite S.
assert(L:cell_nat z parent 64<=cell_nat en parent 64+cell_nat en child 64) by(unfold cell_nat;rewrite T,P,C;apply word_add_no_gain).
lia.
Qed.
End Qz27f9.

Module Qz27fa.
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
Import Qze6b Qz2548 Qz25a9 Qz8b7 Qz4c4 Qzd4 Qz3 Qz492 Qz131b Qz2b4 Qz4a Qzde Qz8b1 Qz1305 Qz473 Qz7 Qz18 Qz716 Qz494 Qz4b7 Qze6f Qz48c Qze93 Qz81 Qz71b Qz1b6a Qze66 Qz5 Qz3b9 Qz3c3 Qz1331.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma push_meter_slots (s t:S) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
w2n rec+104<=w2n ev ->return_bank s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall i,i=32 \/i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest)
Bound (Fit & Side) Width Run Flow i Small.
specialize(Side base cap B Cap);unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold gas_cell;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
unfold outside_interval;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq).
unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_meter_slots (s t:S)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
w2n rec+104<=w2n ev ->return_bank s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i=32 \/i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Bound Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz81.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_meter_slots en z ev rec _ M Fr Ev Stack Bound Bank Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_meter_slots en z ev rec _ M Fr Ev Stack Bound Bank Width Body eq_refl).
Qed.
Section Result.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).

Theorem result_meter (s t:S) p ev rec r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
gas_cell t ev 32=gas_cell s ev 32 /\spendable t ev=spendable s ev.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
pose proof(retdata_scratch_keep s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as Scratch.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bu:return_bank u ev rec).
{ apply(return_bank_frame s u ev rec);[|exact Bank].
intros i I;unfold gas_cell;apply Scratch.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;transitivity(gas_cell u ev i).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_meter_slots u t _ ev rec r Mu Fr (proj1 Iu) Gap Bu);eassumption.
- unfold gas_cell;apply Scratch.
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|].
unfold spendable,cell_nat;rewrite !Keep by auto;reflexivity.
Qed.
End Result.
End Qz27fa.

Module Qz27fb.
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
Import Qz27f9 Qz27fa Qz253f Qz25ab Qz2548 Qz25a9 Qz8b7 Qzf0c Qz48b Qzd4 Qz3 Qz492 Qz1333 Qz1 Qz131b Qz4a Qzde Qz8b1 Qz127b Qz1305 Qz133e Qz18 Qz48c Qz10 Qz5 Qzc Qz3b9 Qz3c3 Qz486 Qz1347 Qz1331.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Theorem failed_arm_meter (s u t:state 64 HostMemory.HostMemory) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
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
w2n child+280<=w2n parent ->
saved_exit u t parent previous bs tx msg fence first /\
gas_cell t parent 32=gas_cell u parent 32 /\spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above.
split.
{ exact(failed_arm_saved s u t child parent previous r bs pl rows n bo arr tx log buf msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow). }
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
assert(Word:forall q,scratchStart<=w2n q ->outside_refund parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i J;unfold gas_cell;apply Word.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }

destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c t failed_message_result parent previous r
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC End Flow)as(Len & Pay).
rewrite Len,Pay;split.
{ unfold gas_cell;apply Word.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
assert(Na:has_word a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return u a _ _ (Var Local(strlit "child")) child _ Fn Name Roll)as(ret & last & Body & ->);exact Name. }
assert(Keep:forall p,frame_record p -> spendable a p=spendable u p).
{ intros p (Lo & Hi & _);change(w2n p+280<=2965299200)in Hi.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(failed_repayment_meter a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite (Keep parent Fr),(Keep child Fc)in H.
Qed.
End Qz27fb.

Module Qz27fc.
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

Import Qzd4 Qz492 Qz17c Qz1 Qz3e4 Qz148 Qz2b4 Qz2b2 Qz4a Qzde Qz2c8 Qz17b Qz8b1 Qz48a Qz18 Qz494 Qz48c Qz81 Qz5 Qz489 Qz1314 Qz17a Qzf0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (parent prev:word 64).
Context (Gap:w2n prev+104<=w2n parent).
Context (Good:S->Prop).
Context (KeepGood:forall s t, (forall i,List.In i [32;64;192] ->gas_cell t parent i=gas_cell s parent i) -> Good s -> Good t).
Lemma meter_copy(s t:S):
frame_record parent ->mapped s ->(w2n parent)+32<dimword 64 ->selected_output_range s scratchStart (w2n prev) ->
evaluate(cleanup_copy,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart (w2n prev)(proj1 M) ltac:(lia) Range Run)as K.
apply(KeepGood s t);[|exact Gi].
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
intros i I;unfold gas_cell;apply K;right;destruct I as[<-|[<-|[<-|[]]]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma meter_release(s t:S) r:
mapped s ->frame_record parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(cleanup_release,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
apply(KeepGood s t);[|exact Gi].
intros i I;unfold gas_cell;apply HK;destruct I as[<-|[<-|[<-|[]]]];rewrite Off by lia;lia.
Qed.
Lemma meter_before_release root(start s t:S) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n prev))) ->
evaluate(dispatch_before_release,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->selected_output_range u scratchStart (w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(meter_copy u t Fr
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.

Theorem meter_message_dispatch root(start s t:S) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->active_child s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n prev))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>meter_before_release root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(meter_release u t _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.

End Dispatch.
End Qz27fc.

Module Qz27fd.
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

Import Qz27fc Qzd4 Qzd2 Qz17c Qz1 Qz495 Qz3e4 Qz148 Qz2b4 Qzde Qz8b1 Qz48a Qz18 Qz48c Qz54 Qz5 Qzf0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context (KeepGood:forall s t, (forall i,List.In i [32;64;192] ->gas_cell t parent i=gas_cell s parent i) -> Good s -> Good t).
Local Lemma good_frame(s t:S):state_frame t=state_frame s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory t=memory s). Qed.
Lemma failed_creation_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160<>panSem.Word(n2w 0) ->
(forall x u,state_frame x=state_frame s ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,u) ->Good u) ->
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
pose proof(read_cell_word _ _ _ _ (Qz1.increment_eval x _ _ (n2w 160) Cx) E) as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn [eval];rewrite E;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite T in Choice.
eapply good_frame with (s:=v);[reflexivity|exact(Arm x v eq_refl Cx Choice)].
Qed.

Theorem meter_failed_creation (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160<>panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall x u o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(failed_creation_choice s u child empty o K Ch Empty Flag
(fun x z E C R=>Arms x z o E C R F) B F). }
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
End Qz27fd.

Module Qz27fe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 ProtectedGlobal Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.
Import Qz498 Qz47a Qz49a Qz48b Qz47b.
Import Qz49b.
Lemma panop_fee_argument {F} state_fee op args (s t:state 64 F) r:
evaluate(unary_statement(gas_fee_name state_fee)(Panop op args),s)=(r,t) ->
(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists amount,eval s(Panop op args)=Some(ValWord amount).
Proof.
intros E Good;set(arg:=Panop op args:exp 64).
assert(A:exists v,eval s arg=Some v).
{ unfold unary_statement in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;fold arg in E.
destruct(eval s arg) as[v|] eqn:R;[eauto|injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad]. }
destruct A as(v & R);assert(Word:exists w,v=ValWord w).
{ unfold arg in R;cbn [eval] in R;destruct(extra.OPT_MMAP _ _) in R;[|discriminate R];destruct(EVERY _ _) in R;[|discriminate R].
destruct(pan_op _ _) in R;[injection R as <-;eauto|discriminate R]. }
destruct Word as[w ->];exists w;exact R.
Qed.
Theorem product_fee_chain {F}(s t:state 64 F) fee op args ev rec tail r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(unary_statement(gas_fee_name fee)(Panop op args),s)=(r,t) ->(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch G Run End;destruct(panop_fee_argument fee op args s t r Run End) as(amount & A).
destruct(gas_fee_call_chain s t fee _ amount ev rec tail r M Ch G A Run End) as(C & W);split;[exact C|lia].
Qed.
End Qz27fe.

Module Qz27ff.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 ProtectedGlobal Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz3d1 Qz2e3.
Import Qz498 Qz47a Qz49a Qz48b Qz47b.
Import Qz27fe Qz49b Qz201c Qz88c Qz1e84 Qz48e Qz4b0 Qz55 Qz56 Qz54.
Definition exceptional_meter {F} ev rec tail (p:prog 64):=forall (s t:state 64 F) x,
mapped s ->current_chain s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")x),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Lemma equal_frame_meter {F}(s t:state 64 F)ev rec tail:memory_globals t=memory_globals s ->current_chain s ev rec tail ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof. intros Same Ch;destruct(same_memory_chain s t ev rec tail Same Ch);split;auto;lia. Qed.
Lemma meter_decl_exception {F} ev rec tail k sh e q:@exceptional_meter F ev rec tail q ->@exceptional_meter F ev rec tail(Dec k sh e q).
Proof.
intros H s t x M Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(q,_)) as[r u] eqn:B in E;injection E as -> <-.
destruct(same_memory_chain s (set_var k v s) ev rec tail eq_refl Ch) as(Ce & W).
destruct(H (set_var k v s) u x M Ce B) as(Cu & Less).
lazymatch goal with |-current_chain ?last _ _ _ /\_=>destruct(same_memory_chain u last ev rec tail eq_refl Cu) as(Ct & Wt) end;split;[exact Ct|lia].
Qed.
Lemma meter_readonly_prefix {F} ev rec tail p q:read_only no_reads p=true ->@exceptional_meter F ev rec tail q ->@exceptional_meter F ev rec tail(Seq p q).
Proof.
intros Check H s t x M Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:P.
- injection E as -> ->;exact(equal_frame_meter s t ev rec tail (read_only_sound _ no_reads_sound p Check _ _ _ (proj1 M) P) Ch).
- destruct(same_memory_chain s u ev rec tail (read_only_sound _ no_reads_sound p Check _ _ _ (proj1 M) P) Ch) as(Cu & Wu).
destruct(H _ _ _ (mapped_preserved _ _ _ _ P M) Cu E) as(Ct & Less);split;[exact Ct|lia].
Qed.
Lemma meter_readonly_binding {F} ev rec tail name key sh args q:
@preserves_call F name ->@exceptional_meter F ev rec tail q ->@exceptional_meter F ev rec tail(DecCall key sh name args q).
Proof.
intros Pure H s t x M Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite(proj1 M) in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[o|]z] eqn:B;[destruct o as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as[r u] eqn:Q in E;injection E as -> <-.
lazymatch type of Q with evaluate(_,?st)=_=>destruct(same_memory_chain s st ev rec tail (Pure _ _ _ _ L (set_locals ls(dec_clock s)) _ _ (proj1 M) B) Ch) as(Ce & We);
destruct(H st u x (mapped_preserved _ _ _ _ B M) Ce Q) as(Cu & Less) end.
lazymatch goal with |-current_chain ?last _ _ _ /\_=>destruct(same_memory_chain u last ev rec tail eq_refl Cu) as(Ct & Wt) end;split;[exact Ct|lia].
- injection E as -> -> <-;eapply equal_frame_meter;[|exact Ch];exact(Pure _ _ _ _ L (set_locals ls(dec_clock s)) _ _ (proj1 M) B).
Qed.
Lemma meter_fee_prefix {F} ev rec tail fee op args q:separated_records ev rec tail ->@exceptional_meter F ev rec tail q ->
@exceptional_meter F ev rec tail(Seq(unary_statement(gas_fee_name fee)(Panop op args))q).
Proof.
intros Geo H s t x M Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(unary_statement(gas_fee_name fee)(Panop op args),s)) as[[r|]u] eqn:P.
- injection E as -> ->;exact(product_fee_chain s t fee op args ev rec tail _ M Ch Geo P (or_intror(ex_intro _ x eq_refl))).
- destruct(product_fee_chain s u fee op args ev rec tail _ M Ch Geo P (or_introl eq_refl)) as(Cu & Wu).
destruct(H _ _ _ (mapped_preserved _ _ _ _ P M) Cu E) as(Ct & Less);split;[exact Ct|lia].
Qed.
Theorem create_finish_raised_meter {F} ev rec tail:separated_records ev rec tail ->@exceptional_meter F ev rec tail(function_body guestFn_create_finish).
Proof.
intro Geo;apply meter_decl_exception,meter_decl_exception,meter_readonly_prefix;[reflexivity|].
apply meter_readonly_prefix;[reflexivity|].
apply meter_readonly_binding;[exact(arithmetic_read_env (strlit "words_of") eq_refl)|].
apply(meter_fee_prefix _ _ _ false);[exact Geo|].
apply(meter_fee_prefix _ _ _ true);[exact Geo|].
intros s t x M Ch E;exact(False_rect _ (creation_install_avoids_evm s t x (proj1 M) E)).
Qed.
End Qz27ff.
