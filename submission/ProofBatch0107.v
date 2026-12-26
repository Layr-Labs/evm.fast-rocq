From Candidate Require Import ProofBatch0053 ProofBatch0094 ProofBatch0006 ProofBatch0000 ProofBatch0073 ProofBatch0002 ProofBatch0054 ProofBatch0056 ProofBatch0039 ProofBatch0046 ProofBatch0080 ProofBatch0040 ProofBatch0011 ProofBatch0044 ProofBatch0051 ProofBatch0055 ProofBatch0105 ProofBatch0062 ProofBatch0012 ProofBatch0043 ProofBatch0057 ProofBatch0095 ProofBatch0106 ProofBatch0085 ProofBatch0023 ProofBatch0071 ProofBatch0022 ProofBatch0066 ProofBatch0072 ProofBatch0013 ProofBatch0007 ProofBatch0082 ProofBatch0004 ProofBatch0003 ProofBatch0081 ProofBatch0061 ProofBatch0091 ProofBatch0092 ProofBatch0102 ProofBatch0099 ProofBatch0033 ProofBatch0014 ProofBatch0063 ProofBatch0021 ProofBatch0077 ProofBatch0078 ProofBatch0093 ProofBatch0084 ProofBatch0001 ProofBatch0089 ProofBatch0088 ProofBatch0060 ProofBatch0096 ProofBatch0100 ProofBatch0086 ProofBatch0064 ProofBatch0005 ProofBatch0024 ProofBatch0059 ProofBatch0058 ProofBatch0079 ProofBatch0101 ProofBatch0067 ProofBatch0010 ProofBatch0075 ProofBatch0035 ProofBatch0034 ProofBatch0045 ProofBatch0097 ProofBatch0026 ProofBatch0083 ProofBatch0070 ProofBatch0009 ProofBatch0036 ProofBatch0038 ProofBatch0042 ProofBatch0028 ProofBatch0032 ProofBatch0018 ProofBatch0090 ProofBatch0098 ProofBatch0104 ProofBatch0069 ProofBatch0103 ProofBatch0037.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module Qz2800.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qz17 Qzefa Qzdeb Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Import Qzc30 Qz50 Qz6b5 Qze1d Qze55.
Import Qz2701 Qz2702 Qz11d3 Qz183 Qz843.
Import Qzf0a Qzefc Qzf1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Lemma peer_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
peers_effect bs pl rows n bo arr tx log builder msg fence first s t ->
(forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i) ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(R & P) Keep (RM & (hp & A & B & Sa & Sb & Ta & Tb & Sep) & La & Lb).
destruct(P msg 152 ltac:(unfold read_peer;auto 6))as(Ma & Ha).
destruct(P msg 160 ltac:(unfold read_peer;auto 6))as(Mb & Hb).
pose proof(Keep 168 (or_introl eq_refl))as Ea.
pose proof(Keep 176 (or_intror eq_refl))as Eb.
unfold gas_cell in Ma,Mb,Ea,Eb.
split;[exact R|];split.
2:{ unfold child_message_links,load_table in *;rewrite Ea,Eb,Ma,Mb;auto. }
exists hp;split;[unfold load_table;rewrite Ea;exact A|].
split;[unfold load_table;rewrite Eb;exact B|].
split;[exact Sa|split;[exact Sb|]].
pose proof RM as(_ & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & _).
assert(WordAt:forall spec,List.In spec message_access_rows ->
gas_cell s msg(record_offset spec)=Word(load_table(memory s)msg(record_offset spec))).
{ intros spec I;destruct(row_binding_member _ _ _ _ spec W I)as(pre & q & rest & E & ((_ & Slot) & _)).
unfold gas_cell in *;unfold load_table;now rewrite Slot. }
split.
- apply Ha;[rewrite A,La;exact(WordAt (Build_record_table 152 20 24 4) ltac:(now left))|exact Ta].
- split;[|exact Sep].
apply Hb;[rewrite B,Lb;exact(WordAt (Build_record_table 160 52 56 4) ltac:(right;now left))|exact Tb].
Qed.
End Qz2800.

Module Qz2801.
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
Import Qz222e Qz27f9 Qz1d6e Qz27fe Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz2da Qz13cb Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz1a85 Qz1bf Qz46 Qze5 Qzd8a Qz1703 Qz1ba9 Qzd57 Qz160d Qz1bed Qz17 Qz90 Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz7e Qz51 Qz1a3 Qz160c Qz5 Qz1d Qz1b14 Qz6b0 Qz1175.
Import Qz2701 Qz2702.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_dispatch_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(kept_class ev rec addr /\w2n rec<=w2n addr) ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
peers_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(simple_peers_cell_dispatch main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys (function_body guestFn_op_tstore)h)in Hit.
change(evaluate(function_body guestFn_op_tstore,h)=(r,y))in Body.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _)Eq) Cell)).
destruct(tstore_peers start h y bs pl rows n bo arr tx first log (n2w 0) address buf msg fence first lo items ev rec kb r addr
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Kbuf) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
exact(peers_trans bs pl rows n bo arr tx log builder msg fence first s h y
(peers_frame bs pl rows n bo arr tx log builder msg fence first s h R Eq) Reg).
Qed.

Theorem tstore_access_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_words s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall i,i=168 \/i=176 ->
peers_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\gas_cell t ev i=gas_cell s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call slot Where.
set(x:=(ev+n2w slot)%w).
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+slot)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>slot ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(tstore_dispatch_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x
D M Base Sys Path Time U P After Fr Gap Lo (proj1 Sx) Fields Rows Fetch Call (conj Cls RxBound) Hd Cell).
Qed.
End Qz2801.

Module Qz2802.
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
Import Qz222e Qz27f9 Qz1d6e Qz27fe Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz2da Qz13cb Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz1a85 Qz1bf Qz46 Qze5 Qzd8a Qz1703 Qz1ba9 Qzd57 Qz160d Qz1bed Qz17 Qz90 Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz7e Qz51 Qz1a3 Qz160c Qz5 Qz1d Qz1b14 Qz6b0 Qz1175.
Import Qz2701 Qz2702.
Import Qz2068 Qz27ff Qz2800 Qz2801 Qz2214.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_read_site input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_words s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
read_head bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->

read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows
(Ix & child & r & a & b & _ & _ & _ & (St & L)) Fetch Call.
pose proof(proj1 Sx)as(E & R & _).
destruct St as(E' & R' & _);unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(tstore_access_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call)as Access.
pose proof(proj1(Access 168 (or_introl eq_refl)))as Post.
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _).
exact(peer_handles s t bs pl rows n bo arr tx log builder msg fence first Post Dom Ix).
- exists ev,rec,a,b;split;[exact Fr|split;[exact Lo|split;[exact Gap|split]]].
+ assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
destruct(tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first (n2w 0) address lo items
D M Base Sys Path Time U P After Fr Gap Lo (proj1 Sx) Floor Rows Fetch Call)as(_ & _ & _ & _ & Live).
exact Live.
+ exact(peer_links s t bs pl rows n bo arr tx log builder msg fence first ev a b Post
(fun i I=>proj2(proj2(Access i I))) L).
Qed.
End Qz2802.

Module Qz2803.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz20b5 Qz25ef Qz20c9 Qz20fe Qz2095 Qz2726 Qz27f7 Qz1 Qz1c5 Qz1c6 Qz1205 Qzf43 Qzf Qz11d3 Qz1911 Qz1985 Qz2cd.
Import Qz2100 Qz2068 Qz2430 Qz2725 Qz20bf Qzd62 Qzdb Qz3 Qz1cad Qz437 Qz436 Qz1bf Qzd8a Qz22 Qz1c9a Qz17 Qz2a3 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1175.
Import Qz113c Qz50.
Import Qz27f8 Qz2802 Qz1d6e Qz1f41 Qzd57.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Definition after_transient:list N:=[84;85;240;241;242;244;245;250;255].
Lemma transient_partition i:List.In i after_self_reads ->i<>93 ->List.In i after_transient.
Proof. unfold after_self_reads,after_transient;cbn[List.In];intros H Ne;assert(93<>i)by congruence;tauto. Qed.

Theorem boundary_reads_transient input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
transaction_fields_after_record x tx /\exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_transient head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_self_reads head edge.
Proof.
intros D start main builder Sys Path U P Time Before After Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 93)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (transient_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
destruct(layout_funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path Hit Time Funding)
as(_ & _ & root & stack & ev & rec & tail & l & N & X & C & Buf).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Read as(_ & child & r & aa & ak & _ & Low & _ & ((_ & R & _) & _)).
pose proof(proj1(proj1 X))as(_ & Cur & _);rewrite Cur in R;injection R as <-.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields & kb & ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
unfold w2w in Fetch;rewrite Code in Fetch.
assert(Fa:transaction_fields_after_record a tx).
{ apply(transaction_field_floor_frame x a tx Fields);intros spec J;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Frame:memory a=memory x). }
pose proof(tstore_read_site input ctxt s0 k sys a b ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys (reached_trans _ _ _ _ _ _ Path Hit) ltac:(destruct(evaluate(main,sys))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);cbn in Time;lia)
U P After Fr Gap Low (proj1 X) Fa
(rows_frame_step x a bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Frame Rows)
Read Fetch Run)as(Ix & Warm).
split;intros;assumption.
Qed.
End Qz2803.

Module Qz2804.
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
Import Qzd6b Qz1f1b Qz1eef Qz1ef2 Qz1cc4 Qz21e4 Qz222d Qz10cd Qz2293 Qz229b Qz1d6f Qz248f Qz1d93 Qz1f12 Qz1d94 Qz1d95 Qzd62 Qz170d Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qz2a5 Qzf16 Qz1247 Qz17e Qz16f6 Qz16f1 Qz1710 Qz16f5 Qz16f8 Qz46 Qze5 Qz1688 Qzf1d Qz12dd Qzf1e Qz17 Qzdfe Qzded Qz19a2 Qza4 Qz63 Qz2ff Qz1a6 Qz3c Qz31f Qz7e Qz50 Qz843 Qzefd Qzd6c Qz5 Qz67b Qz9fd Qz100d Qz9ec Qz6b7 Qz170f Qz6b0 Qzf80 Qz9f7 Qz1175 Qz889 Qz8c Qz4b.
Import Qz16ea.
Import Qz2704.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz1a68 Qz1a6a Qz2703 Qz27fa Qz2717 Qz251d.
Lemma runtime_warm_reads {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order c msg ->pinned_reads origin c bs tx msg ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
pinned_reads origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Rx Warm0 Reads Run.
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
pose proof Layout as(_ & _ & _ & _ & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:message_warm_order e msg).
{ apply(message_warm_order_frame c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold contained_word in Cptr;lia|exact Warm0]. }
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
apply(pinned_frame origin u2 _ bs tx msg Final).
refine(resident_set_reads origin e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b
(block_key_address bs) _ v2 Layout _ Tb2 _ Me T K V Run2 _).
- apply in_or_app;right;rewrite Warm;right;now left.
- apply(older_row_query e hp b _ Tb2).
destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B.
rewrite Wb0;lia.
- apply(pinned_frame origin z1 e bs tx msg eq_refl).
exact(pinned_peers origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1 Rz1
(read_peers_key c1 z1 bs pl rows n bo arr tx log builder msg fence first (proj1 Order) (proj2 Order) G1 D1 B1 U1 Rc1)
D1 (pinned_frame origin c c1 bs tx msg eq_refl Reads)).
Qed.

Lemma storage_warm_reads {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order c msg ->pinned_reads origin c bs tx msg ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
pinned_reads origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Prefix.
refine(runtime_warm_reads origin c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v M Fr Ev Sk Car Links Order _).
destruct Prefix as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay.
Qed.
End Qz2804.

Module Qz2805.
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
Import Qzd6b Qz1f1b Qz1eef Qz1ef2 Qz1cc4 Qz21e4 Qz222d Qz10cd Qz2293 Qz229b Qz1d6f Qz248f Qz1d93 Qz1f12 Qz1d94 Qz1d95 Qzd62 Qz170d Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qz2a5 Qzf16 Qz1247 Qz17e Qz16f6 Qz16f1 Qz1710 Qz16f5 Qz16f8 Qz46 Qze5 Qz1688 Qzf1d Qz12dd Qzf1e Qz17 Qzdfe Qzded Qz19a2 Qza4 Qz63 Qz2ff Qz1a6 Qz3c Qz31f Qz7e Qz50 Qz843 Qzefd Qzd6c Qz5 Qz67b Qz9fd Qz100d Qz9ec Qz6b7 Qz170f Qz6b0 Qzf80 Qz9f7 Qz1175 Qz889 Qz8c Qz4b.
Import Qz16ea.
Import Qz2704.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz1a68 Qz2804 Qz1a6a Qz2702 Qz27fa Qz2703.
Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)).
Hypothesis Order:storage_key_order bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.

Local Abbreviation Cx:=(fun x:state 64 F=>cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma sload_before_reads (origin x y:state 64 F)site f args body ls rt v:
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
Qz7e.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Cx x ->message_warm_order x msg ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first ->
pinned_reads origin x bs tx msg ->pinned_reads origin y bs tx msg.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Ry Reads.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
exact(storage_warm_reads origin c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb
Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L Order
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Warm
(pinned_frame origin x c bs tx msg eq_refl Reads) Run). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n heap_limit ->memory y u=memory x u) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(binding_heap x ev (strlit "stack_pop") args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W).
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
pose proof Rx as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first Rx Ry _ D Reads).
destruct W as[W|[W|W]].
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;lia.
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;right;lia.
- exact(read_peers_key x y bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order) Gl D B W Rx).
Qed.
End Prelude.
End Qz2805.

Module Qz2806.
Import Qz16ea.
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
Import Qz993 Qz2137 Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qz1 Qzf16 Qz17e Qz16f6 Qz1710 Qz16f8 Qze5 Qzf1d Qz17 Qzdfe Qzded Qz63 Qz3c Qz1187 Qz115a Qzf17 Qz50 Qz843 Qzd6c Qz5 Qz9fd Qz9ec Qz6b7 Qz170f Qz6b0 Qzd66 Qz889 Qz8c.
Import Qz2701 Qz2712 Qz2703 Qz1a68 Qz27fa.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* On a storage access the selected table is the second warm row.
   The 52-byte temporary key lies below the journal and the message. *)
Lemma transaction_storage_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->has_word s(strlit "k")key ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->read_peers s t bs tx msg.
Proof.
intros G M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) "k" tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).

assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).

refine(read_peers_trans s en t bs tx msg (read_peers_frame s en bs tx msg Entry) _).
refine(read_peers_trans en fin t bs tx msg _ (read_peers_frame fin t bs tx msg Exit)).
refine(nonread_mutation_peers en fin bs pl rows n bo arr tx log builder msg fence first row (table_address item) rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G) Member ltac:(discriminate) ltac:(discriminate)
SlotE Me T _).
left;exists key,(n2w 1);exact(conj K(conj V Body)).
Qed.
End Qz2806.

Module Qz2807.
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
Import Qz1a55 Qz1a68 Qz1aa1 Qz1a93 Qz6b5 Qzd62 Qz3 Qz437 Qz1a9f Qz1a88 Qz177c Qz436 Qz1a85 Qz22 Qzd57 Qz17 Qz9e3 Qz2ff Qz60f Qz13d7 Qz7e Qz115a Qzc77 Qz1a3 Qz5 Qz67b Qz1d Qz1aa0 Qz1454 Qz6b0 Qz162.
Import Qzdb Qz46 Qz2704.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem storage_witness_reads origin input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time (Idx & Pins).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(J:24<=journal_bytes)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log journal_bytes a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h & os & fs & ws & Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as <-.
assert(Frame:forall a,undo_read_cell s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r & b & len & Ir & _ & Sg & C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }

split.
- exact(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws Lay P (proj1 Span) D Byte Idx Frame).
- intros off I;rewrite <-(Pins off I);unfold gas_cell;apply Frame;right;right;left.
unfold contained_word;destruct I as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2807.

Module Qz2808.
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
Import Qz1f1b Qz1ef2 Qz1cc4 Qz21e4 Qz1efd Qz22b1 Qz1f40 Qz2292 Qz1efc Qz20fd Qz1a55 Qz248f Qz2499 Qz24a0 Qz24a1 Qz249a Qz2495 Qz2490 Qz2496 Qz1a6b Qz1f39 Qz2132 Qz2133 Qz213a Qz1d6e Qz1f1f Qz1f22 Qz2138 Qz1f0f Qz1f21 Qz1cc2 Qz1f2c Qz213b Qz1f42 Qz1cc0 Qz109f Qz1185 Qzd62 Qzdb Qz3 Qz16f3 Qz1 Qz159 Qz17e Qz16f6 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qzea5 Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz63b Qz31f Qz7e Qz12f9 Qz1187 Qz115a Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz1f31 Qz6b7 Qz170f Qz1175 Qz1830 Qz8c Qz4b.
Import Qz1a68 Qz1a6a Qz27fa Qz2703 Qz2806 Qz2714 Qz2807.
Import Qz2704.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem readable_storage_read_handles {F}(origin head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->pinned_reads origin c bs tx msg ->
(forall before last,reached read_storage_body c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->pinned_reads origin before bs tx msg ->pinned_reads origin last bs tx msg) ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->pinned_reads origin t bs tx msg.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\(G mid /\R mid) /\pinned_reads origin mid bs tx msg).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
- split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(readable_block_frame z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
split.
+ pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
+ assert(Post:G mid /\R mid).
{ refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
split;[exact Post|].
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)as Rx.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mid (proj1 Post))as Ry.
refine(pinned_peers origin x1 mid bs pl rows n bo arr tx log builder msg fence first Rx Ry
(transaction_storage_peers x1 mid bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
Rx Mx (bind_same _ _ _) Mark) (proj1(evaluate_invariants _ _ _ _ Mark)) _).
apply(pinned_frame origin z1 x1 bs tx msg eq_refl).
exact(pinned_peers origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(rt_same x1 z1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)
(read_peers_key c1 z1 bs pl rows n bo arr tx log builder msg fence first BL (proj2 Order) G1 D1 B1 U1 Rc1)
D1 (pinned_frame origin c c1 bs tx msg eq_refl Idx)).
}
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid & last & L & End & Close & A & Km & Cm & (Gm & Rm) & Im).
apply(pinned_frame origin last t bs tx msg Close).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(pinned_frame origin mid last bs tx msg Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(pinned_frame origin done_ last bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:pinned_reads origin marked bs tx msg).
{ exact(block_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked (proj1 W))
(readable_block_frame mid mark bs addr Entry Km) Mk K Write (pinned_frame origin mid mark bs tx msg Entry Im)). }
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read);[|exact(pinned_frame origin marked before bs tx msg Next Ik)].
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.

Theorem readable_beacon_get_storage_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->pinned_reads origin c bs tx msg ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(readable_storage_read_handles origin head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_reads origin input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End Ib).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qz2808.

Module Qz2809.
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
Import Qzedd Qzed7 Qz464 Qz2485 Qz1eed Qz1ef2 Qz1cc4 Qz1efd Qz2292 Qz1d80 Qz1d7c Qz1d6f Qz1f11 Qz1a55 Qz1a48 Qz248f Qz2494 Qz2496 Qz1a59 Qz1a6b Qz1ef3 Qz1f12 Qz1eea Qz1d99 Qz248c Qz1f1e Qz1d6e Qz1f1f Qz1d95 Qz1f34 Qz1ee9 Qz1da0 Qz1da1 Qz1d9f Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz2a5 Qz1 Qz160b Qz1403 Qz13d6 Qz16f9 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qzd57 Qz160d Qz45b Qzf1e Qz17 Qz946 Qzdfe Qz1bdc Qz944 Qz1aab Qz2ff Qz60f Qz945 Qzef9 Qz19d Qz996 Qz31f Qz7e Qz9ff Qz12f9 Qz51 Qz1950 Qz1a3 Qz160c Qz1a51 Qz5 Qz100d Qze5f Qz1d Qz13e9 Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Import Qz2704.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz1a68 Qz1a6a Qz2808.
Theorem readable_sload_get_reads origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->pinned_reads origin x bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep Gh Rh At Here En Run Time Reads.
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
exact(readable_beacon_get_storage_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Reads) Run Time).
Qed.
End Qz2809.

Module Qz280a.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qzedd Qzed7 Qz464 Qz2485 Qz1eed Qz1ef2 Qz1cc4 Qz1efd Qz2292 Qz1d80 Qz1d7c Qz1d6f Qz1f11 Qz1a55 Qz1a48 Qz248f Qz2494 Qz2496 Qz1a59 Qz1a6b Qz1ef3 Qz1f12 Qz1eea Qz1d99 Qz248c Qz1f1e Qz1d6e Qz1f1f Qz1d95 Qz1f34 Qz1ee9 Qz1da0 Qz1da1 Qz1d9f Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz2a5 Qz1 Qz160b Qz1403 Qz13d6 Qz16f9 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qzd57 Qz160d Qz45b Qzf1e Qz17 Qz946 Qzdfe Qz1bdc Qz944 Qz1aab Qz2ff Qz60f Qz945 Qzef9 Qz19d Qz996 Qz31f Qz7e Qz9ff Qz12f9 Qz51 Qz1950 Qz1a3 Qz160c Qz1a51 Qz5 Qz100d Qze5f Qz1d Qz13e9 Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Import Qz2704.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz19a2 Qz2497 Qz1175 Qz1a68 Qz2702 Qz2703 Qz1efc Qz2805 Qz2809 Qz2492.
Theorem readable_sload_reads_exit origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
message_warm_order h msg ->transaction_fields_after_record h tx ->
pinned_reads origin h bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Warm Fields Reads.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y:state 64 HostMemory=>pinned_reads origin y bs tx msg).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte (Hx & Gx & Rx).
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
split;[|exact(conj Gy (operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx))].
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head y Gy)as B.
pose proof A as(top & _ & _ & _ & H & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first A B
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y top A B H Dom Byte _)) Dom Hx).
intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj Reads (conj Gh Rh)) Run _).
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
assert(Gz:G z).
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first A B
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z hp A B H Dom Byte _)) Dom LiveX).
intros loc L E;apply LowW;exact(N.le_trans _ _ _ E Lim). }
split;[exact Gz|].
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
destruct(readable_sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(top & _ & _ & _ & H & _).
refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first A B
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top A B H Dom Byte _)) Dom LiveX).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(readable_sload_get_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia))as(Keep & Rest).
split;[|exact Rest].
exact(readable_sload_get_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep Gh Rh Visit Here En Body ltac:(lia) LiveX).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(readable_sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct(readable_sload_early_records h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _)) Order PL x site f args
(fun q u L=>All q u(lreach_reached _ _ _ _ L)) Cache Warm Fields Visit Here (or_introl Allowed))as(_ & Wx & _ & Cx & _).
exact(sload_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _)) Order PL origin x z site f args body ls rt v
Visit Here Allowed En Body (proj1 Current) (All _ _ At) Cx Wx
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz) LiveX).
Qed.
End Qz280a.

Module Qz280b.
Import Qz1aa2 Qz1f39 Qzea5.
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
Import Qzedd Qzed7 Qz464 Qz2485 Qz1eed Qz1ef2 Qz1cc4 Qz1efd Qz2292 Qz1d80 Qz1d7c Qz1d6f Qz1f11 Qz1a55 Qz1a48 Qz248f Qz2494 Qz2496 Qz1a59 Qz1a6b Qz1ef3 Qz1f12 Qz1eea Qz1d99 Qz248c Qz1f1e Qz1d6e Qz1f1f Qz1d95 Qz1f34 Qz1ee9 Qz1da0 Qz1da1 Qz1d9f Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz2a5 Qz1 Qz160b Qz1403 Qz13d6 Qz16f9 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qzd57 Qz160d Qz45b Qzf1e Qz17 Qz946 Qzdfe Qz1bdc Qz944 Qz1aab Qz2ff Qz60f Qz945 Qzef9 Qz19d Qz996 Qz31f Qz7e Qz9ff Qz12f9 Qz51 Qz1950 Qz1a3 Qz160c Qz1a51 Qz5 Qz100d Qze5f Qz1d Qz13e9 Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Import Qz2704.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz1a68 Qz1a6a Qz2702 Qz2703 Qz280a Qz19a2 Qz1175 Qz2497.
Theorem sload_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->(installed_key_before start pl \/w2n kb+128<=w2n pl) ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->readable_block s bs target ->
witness_cache_after_workspaces start ws ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->cache_locations pl bs msg cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
message_warm_order s msg ->transaction_fields_after_record s tx ->beacon_reads s bs tx msg ->pinned_reads s t bs tx msg.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run Warm Fields Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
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
pose proof(cache_input_gap pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia) ltac:(lia) Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=pinned_reads s t bs tx msg).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & Qt & St);exact(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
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
destruct(readable_sload_reservations_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End)
as(Reserve & Ry & Bank).
assert(Wh:message_warm_order h msg).
{ apply(message_warm_order_frame s h msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s). }
assert(Fh:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s). }
pose proof(readable_sload_reads_exit s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End Wh Fh (pinned_frame s s h bs tx msg Eq (conj Reads(fun _ _=>eq_refl))))as ReadY.
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof(peers_low bs pl rows n bo arr tx log builder msg fence first y y t
(peers_frame bs pl rows n bo arr tx log builder msg fence first y y RM eq_refl) Dm Byte
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto) Words)as(Rt & Peers).
exact(pinned_peers s y t bs pl rows n bo arr tx log builder msg fence first RM Rt Peers Dm ReadY).
Qed.
End Qz280b.

Module Qz280c.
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
Import Qz21e4 Qz1d7c Qz21c8 Qz20cd Qz22bd Qz22be Qz22c2 Qz1f41 Qz1f42 Qzd62 Qzdb Qz3 Qz160b Qz2da Qz13d6 Qz436 Qz1bf Qz46 Qze5 Qzd8a Qz1192 Qz1bed Qzf1e Qz17 Qz19a2 Qz60f Qz7e Qz5 Qz1d Qz1b14 Qz1175 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem sload_access_cells input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R K Layout Fetch Call i I.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
unfold gas_cell;set(x:=(ev+n2w i)%w).
pose proof(proj1 Live)as Sx.
pose proof(executing_stack_floor s ev rec Sx)as Lo.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->j<>i ->x<>(ev+n2w j)%w)
by(intros j J Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros j J;apply Ne;cbn in J;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros j J;apply Ne;cbn in J;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End Qz280c.

Module Qz280d.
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
Import Qzd6b Qz21e4 Qz2119 Qz2121 Qz22a7 Qz2127 Qz2126 Qz2122 Qz319 Qzdb Qz1 Qz1718 Qz1721 Qz171d Qz1a85 Qz46 Qzd57 Qz1611 Qz17 Qzefa Qz11a1 Qzd6c Qz5 Qz67b Qz9fd Qz1605 Qz1a91 Qz6b0 Qz162 Qzd66 Qz1173 Qz889 Qze55 Qz4b.
Import Qz2701 Qz22b1 Qz22b2 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem selected_read_peers {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
read_peers s t bs tx msg.
Proof.
intros M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _ & _ & Block & Tx & Warm & G & ND & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:forall stop,heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
(forall q b len a,List.In q active ->table_address q<>table_address outer ->
instance_segments q b len ->contained_word b len a ->memory t a=memory s a) ->
read_peers s t bs tx msg).
{ intros stop Pt Align Grow Keep Peer.
unfold active in *.
rename G into Group.
set(sp:=Build_record_table 32 20 24 8).
assert(Sp:List.In sp tx_rows)by(unfold sp;cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
assert(Id0:table_address outer=table_address item).
{ pose proof(proj2 Slot)as So;pose proof(proj2 Sl)as Sq;change(gas_cell s tx 32=Word(table_address item))in Sq;congruence. }
intros base off P;split.
- unfold gas_cell;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+ apply(Keep bs 80);[left;left;left;auto|left;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h r ReadSlot Tr;apply(truncate_row_segments s t h r Tr D B).
pose proof(peer_location s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P ReadSlot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Distinct:table_address item<>table_address r).
{ destruct Loc as[Old|[(Fresh & spec & Member & E & ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address rest0)(table_address item) Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ change(record_offset sp)with 32;destruct P as[(Q & _)|[(_ & [A|A])|(Q & _)]];try rewrite Q in *;lia. }
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
apply(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address(rest0++warm))(table_address item) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell;refine(Peer r b len a I _ Seg Cell);rewrite Id0;exact(not_eq_sym Distinct). }
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell s tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique s hp hp outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+ destruct(miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro (created_outer_query s bs tx msg fence first hp outer target Created (proj2 Slot) H Ro)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
+ destruct(miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro (storage_early_query s tx hp log kb outer registry target Live Early)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
+ destruct(scratch_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro High ltac:(lia) Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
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
as(stop & row & Pt & Aln & Grow & Id & _ & _ & Gt & Keep & Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End Qz280d.

Module Qz280e.

Import Qz9e3 Qz891.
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
Import Qz210b Qz2152 Qz215a Qz215c Qz1f1f Qz162.
Import Qz1ef2 Qz1cc4 Qz1f40 Qz212e Qz215b Qz20fd Qz1a55 Qz1a6b Qz2122 Qz1d6e Qz2110 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz1605 Qz1830.
Import Qz1a59 Qz2369 Qz1efc Qz24af Qz9fd Qz67b.
Import Qzf0b Qz22b4 Qz2715 Qz2704 Qz280d Qz255a Qz2292 Qz1ebf Qz115a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem sstore_read_selection origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->pinned_reads origin s bs tx msg ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\pinned_reads origin en bs tx msg /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Pins Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:pinned_reads origin after bs tx msg).
{ exact(located_optional_reads origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target (account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Pins)). }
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
split;[exact(pinned_frame origin after x bs tx msg E Save)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem located_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->pinned_reads origin y bs tx msg ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\pinned_reads origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_read_selection origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Marks Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Rec & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
pose proof(selected_read_peers en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia) After Older A K T ltac:(right;destruct Position;[left;lia|now right]) Update)as Peers.
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame
(pinned_peers origin en fin bs pl rows n bo arr tx log builder msg fence first (RM en Ge) (RM fin Gf) Peers
(proj1(evaluate_invariants _ _ _ _ Update)) Rec)).
Qed.
End Qz280e.

Module Qz280f.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1ef2 Qz1cc4 Qz2292 Qz1efc Qz20dd Qz1a55 Qz248f Qz2499 Qz249a Qz2495 Qz2490 Qz1a6b Qz213a Qz1d6e Qz1f1f Qz213b Qz109f Qz1185 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qz1158 Qzd57 Qzea5 Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz63b Qz31f Qz7e Qz12f9 Qz115a Qz50 Qz2041 Qz1a3 Qzd6c Qz5 Qz100d Qz1d Qz9ec Qz1f31 Qz6b7 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz2704 Qz2714 Qz2807.
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem readable_beacon_original_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->pinned_reads origin c bs tx msg ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(pinned_frame origin c t bs tx msg Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(pinned_frame origin done_ t bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:pinned_reads origin marked bs tx msg).
{ exact(block_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked (proj1 W))
(readable_block_frame c mark bs addr Entry Key) Mk K Write (pinned_frame origin c mark bs tx msg Entry Idx)). }
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(storage_witness_reads origin input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End (pinned_frame origin marked before bs tx msg Next Ik)).
apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qz280f.

Module Qz2810.
Import Qz1aa2.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qz1f1b Qz1ef2 Qz1cc4 Qz21e4 Qz1efd Qz22b1 Qz1f40 Qz2292 Qz1efc Qz20fd Qz1a55 Qz248f Qz2499 Qz24a0 Qz24a1 Qz249a Qz2495 Qz2490 Qz2496 Qz1a6b Qz1f39 Qz2132 Qz2133 Qz213a Qz1d6e Qz1f1f Qz1f22 Qz2138 Qz1f0f Qz1f21 Qz1cc2 Qz1f2c Qz213b Qz1f42 Qz1cc0 Qz109f Qz1185 Qzd62 Qzdb Qz3 Qz16f3 Qz1 Qz159 Qz17e Qz16f6 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qzea5 Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz63b Qz31f Qz7e Qz12f9 Qz1187 Qz115a Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz1f31 Qz6b7 Qz170f Qz1175 Qz1830 Qz8c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2704 Qz280f Qz2808.
Theorem store_original_reads origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz7e.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(pinned_reads origin x bs tx msg ->pinned_reads origin t bs tx msg).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(readable_beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(readable_beacon_original_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Ix) Run Time).
Qed.
Theorem store_current_reads origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
pinned_reads origin x bs tx msg ->(G t /\R t) /\pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix.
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
split.
{ exact(readable_beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ OriginHead (cache_input_gap pl bs msg next ltac:(lia) ltac:(lia) LocZ)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
{
exact(readable_beacon_get_storage_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(pinned_frame origin x c bs tx msg eq_refl Ix) Run Time). }
Qed.
End Qz2810.

Module Qz2811.
Import Qz1aa2.
Import Qz9e3 Qz891.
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
Import Qz214b Qz1ef2 Qz1cc4 Qz21e4 Qz249b Qz22b1 Qz249f Qz24a4 Qz1f40 Qz2292 Qz1d7c Qz1efc Qz20fd Qz1a55 Qz248f Qz24a0 Qz24a1 Qz249a Qz1a59 Qz1a6b Qz24a3 Qz24a5 Qz24a6 Qz1f39 Qz2132 Qz2133 Qz2135 Qz214a Qz2136 Qz22a1 Qz2161 Qz1d6e Qz1f1f Qz1f41 Qz248b Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qzf16 Qz160b Qz13d6 Qz352 Qz16f9 Qz1710 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qzd8a Qz1ba9 Qz1688 Qzd57 Qz1192 Qz160d Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz115a Qz50 Qz51 Qz1a3 Qz160c Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz31f Qz1f15 Qz1efd Qz2704 Qz2702 Qz27fa Qz2810 Qz2804 Qz255b Qz24b3 Qz22a0 Qz1ebf Qz1d6f Qzd6c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem store_body_reads origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
(created_key h bs tx msg fence first target \/separated_block_account_key bs target) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->

G h ->R h items ->
let Live:=fun u=>G u /\pinned_reads origin u bs tx msg /\pending_reservations h u bs pl rows n bo arr tx log builder msg fence first in
pinned_reads origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Live x ->Qz7e.entry_call x(strlit "set_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->G t /\pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Done:Live t);[|exact(conj(proj1 Done)(proj1(proj2 Done)))].
refine(sstore_flow h t ev Live r lower M Ev Fr _ _ (conj Gh(conj Ih(fun _ _ RX=>RX))) Run Good Time).
- intros x y Mx Op (Gx & Ix & Pre).
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
refine(conj Gy(conj _ (pending_operand h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Op Pre))).
destruct Op as(_ & Dm & B & W).
pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM y Gy)
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp (RM x Gx)(RM y Gy) H Dm B _)) Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here (Gx & Ix & Pre) En Body Bound.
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
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx (conj Gl(conj Dom(conj Byte _))) Gx).
intros ptr H;change scratchStart with (w2n heap_limit)in H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- exact(evm_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia) Before ltac:(lia) O BA Low Gl Dom Byte W).
- exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL (proj1 Order) Gap ltac:(lia) O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM z Gz) _ Dom Ix).
pose proof(RM x Gx)as(top & _ & _ & _ & H & _ & Cap & _).
destruct Eff as[S|[W|W]].
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (RM x Gx)(RM z Gz) H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (RM x Gx)(RM z Gz) H Dom Byte _)).
intros;apply W;right;lia.
- exact(read_peers_key x z bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order) Gl Dom Byte W (RM x Gx)). }
refine(pending_buffer h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(saved_warm_entry head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_ & Rx).
destruct(proj2(readable_sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(runtime_warm_reads origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML Order (RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix) Body). }
intros _ X RX;specialize(Pre (RM x Gx) X RX).
exact(storage_warm_reservations head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body X (preserve_reservations_frame x e bs tx msg fence first eq_refl X Pre)).
+ destruct(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx & Step).
destruct(store_original_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz & _) & Keep). refine(conj Gz(conj (Keep Ix) _)).
intros _;exact(preserve_reservations_trans h x z bs tx msg fence first (Pre Rx) Step).
+ pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:readable_block x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(created_key_reads x bs tx msg fence first target (created_key_keep h x bs tx msg fence first target (Pre (RM x Gx)) Created) Index))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target (RM x Gx) Index Pos). }
destruct(store_current_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz & _) & Iz).
refine(conj Gz(conj Iz _)).
intros _;refine(preserve_reservations_trans h x z bs tx msg fence first (Pre (RM x Gx)) _).
destruct Position as[Created|Pos].
* exact(proj2(created_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Created Pre Gh Rh At Here En Body Bound Index)).
* exact(proj2(saved_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2(proj1(proj2(proj1 Ih)))) Pos) Cache Sep PW Placed Loc Pos Gh Rh At Here En Body Bound Index)).
+ exact(Write site args x p ls rt v z At Here (conj Gx(conj Ix Pre)) En Body Bound).
Qed.
End Qz2811.

Module Qz2812.
Import Qz9e3 Qz891.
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
Import Qzd6b Qz21e4 Qz22b1 Qz249f Qz22b2 Qz2119 Qz2121 Qz1efc Qz1a55 Qz1a59 Qz2338 Qz233a Qz1a6b Qz2127 Qz2122 Qz1d6e Qz1f42 Qz2110 Qzd62 Qz319 Qzdb Qz3 Qz1 Qz1718 Qz1721 Qz171d Qz436 Qz1a85 Qz46 Qz31a Qzd57 Qz1611 Qz17 Qz946 Qz2ff Qz60f Qz7e Qz115a Qz50 Qzefa Qz1a3 Qz11a1 Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz1605 Qz1a91 Qz6b0 Qz162 Qzd66 Qz1173 Qz889 Qze55 Qz1830 Qz4b.
Import Qz280d Qz2719 Qz2704 Qz2543.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem created_read_selection origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
created_key s bs tx msg fence first target ->read_indexes s bs tx ->pinned_reads origin s bs tx msg ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\(preserves_reservations s en bs tx msg fence first /\pinned_reads origin en bs tx msg) /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Marks Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path))as M.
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
D Map Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:preserves_reservations s after bs tx msg fence first).
{ apply(preserve_reservations_trans s account after bs tx msg fence first (preserve_reservations_frame s account bs tx msg fence first Entry)).
exact(resident_reservations input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase
Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))). }
assert(Rec:pinned_reads origin after bs tx msg).
{ exact(resident_optional_reads origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Marks)). }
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
split;[refine(conj _ (pinned_frame origin after x bs tx msg E Rec));exact(preserve_reservations_trans s after x bs tx msg fence first Save (preserve_reservations_frame after x bs tx msg fence first E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem created_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->pinned_reads origin y bs tx msg ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\pinned_reads origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
destruct(created_read_selection origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Marks Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & (Save & Rec) & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target Save Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
pose proof(resident_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
pose proof(selected_read_peers en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia) After Older A K T (or_introl(created_key_keep y en bs tx msg fence first target Save Position)) Update)as Peers.
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame
(pinned_peers origin en fin bs pl rows n bo arr tx log builder msg fence first (RM en Ge) (RM fin Gf) Peers
(proj1(evaluate_invariants _ _ _ _ Update)) Rec)).
Qed.
End Qz2812.

Module Qz2813.
Import Qz9e3 Qz891.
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
Import Qz214b Qz1ef2 Qz1cc4 Qz21e4 Qz249b Qz22b1 Qz249f Qz24a4 Qz1f40 Qz2292 Qz1d7c Qz1efc Qz20fd Qz1a55 Qz248f Qz24a0 Qz24a1 Qz249a Qz1a59 Qz1a6b Qz24a3 Qz24a5 Qz24a6 Qz1f39 Qz2132 Qz2133 Qz2135 Qz214a Qz2136 Qz22a1 Qz2161 Qz1d6e Qz1f1f Qz1f41 Qz248b Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qzf16 Qz160b Qz13d6 Qz352 Qz16f9 Qz1710 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qzd8a Qz1ba9 Qz1688 Qzd57 Qz1192 Qz160d Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz115a Qz50 Qz51 Qz1a3 Qz160c Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qzd6c Qz280e Qz24b1 Qz255b Qz1ebf Qz2811 Qz2704 Qz2812.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_body_pinned origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
(created_key h bs tx msg fence first target \/separated_block_account_key bs target) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
remaining_links h tx ->
G h ->R h items ->
pinned_reads origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->G t /\pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(store_body_reads origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here (Gx & Pins & Pre) En Body Bound.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(created_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_ & Rows & _) & _);exact Rows.
- destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_ & Rows & _);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(storage_buffer_rows y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia) Ry)as Wy.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(read_indexes_state_frame x y bs tx eq_refl Ix)as Iy.
assert(Result:G z /\pinned_reads origin z bs tx msg /\
(runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->preserves_reservations y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(created_top_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Iy (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg Older Body Bound)as Post.
destruct(created_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position)
(pinned_frame origin x y bs tx msg eq_refl Pins) Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz Post)).
- destruct(located_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
(pinned_frame origin x y bs tx msg eq_refl Pins) Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz(set_storage_top_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz & Iz & Post).
refine(conj Gz(conj Iz _)).
intro Rt;refine(preserve_reservations_trans h x z bs tx msg fence first (Pre (RM x Gx)) _).
exact(preserve_reservations_trans x y z bs tx msg fence first (preserve_reservations_frame x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qz2813.

Module Qz2814.
Import Qzea5 Qz9e3 Qz891.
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
Import Qz214b Qz1ef2 Qz1cc4 Qz21e4 Qz249b Qz22b1 Qz249f Qz24a4 Qz1f40 Qz2292 Qz1d7c Qz20fd Qz1a55 Qz248f Qz24a0 Qz24a1 Qz249a Qz1a59 Qz1a6b Qz24a3 Qz24a5 Qz24a6 Qz1f39 Qz2132 Qz2133 Qz2135 Qz214a Qz2136 Qz22a1 Qz2161 Qz1d6e Qz1f1f Qz1f41 Qz248b Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qzf16 Qz160b Qz13d6 Qz352 Qz16f9 Qz1710 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qzd8a Qz1ba9 Qz1688 Qzd57 Qz1192 Qz160d Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz115a Qz50 Qz51 Qz1a3 Qz160c Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz1a68 Qz242d Qz2813 Qz2705 Qz2704 Qz1efc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first s ev ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->remaining_links s tx ->w2n msg+176<=lo ->beacon_reads s bs tx msg ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
pinned_reads s t bs tx msg /\active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
pose proof Loc as(pm0 & addr0 & P0 & C0 & K0 & L0).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))
as(cm & target & Ptr & Cell & Safe & Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(simple2_reads_dispatch 85 (or_introl eq_refl) main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first (proj1(proj1 Live)) Path Fetch Ms Fr Gap
(executing_stack_floor s ev rec(proj1 Live)) _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:remaining_links h tx)by(exact(proj2(call_records_frame s h tx msg Eq)Marks)).
assert(Mode:created_key h bs tx msg fence first target \/Qz1ebf.separated_block_account_key bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Created). }
pose proof(sstore_body_pinned s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(lreach_reached _ _ _ _ A)) Safe Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep Mode PW (cache_placed_eq s h ws bs Eq Placed) Location Hm
HereG
(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia) After Eq Rows)
(pinned_frame s s h bs tx msg Eq (conj Reads(fun _ _=>eq_refl))) Older Above Eval Good End)as(Gy & Pins).
exact(conj(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h y Gy)Pins).
Qed.
End Qz2814.

Module Qz2815.
Import Qzea5.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz20b5 Qz2100 Qz20fe Qz1a55 Qz1a48 Qz1f36 Qzd62 Qz3 Qz436 Qz191e Qz1bf Qzd8a Qzd57 Qz1ad0 Qz17 Qz2a3 Qz60f Qz1911 Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz210a Qz1f41 Qz15e6 Qz1192 Qz11da Qz160c Qz160b Qz1cb5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Import Qz2014 Qz2068 Qz2722 Qz248f Qz2430 Qz280b Qz280c Qz2541 Qz1efc Qzf0a Qzdb Qz843.
Import Qz1d7c Qzef9 Qz2814 Qz254b Qz255f Qz24ac Qz22b9 Qz228a Qz242d Qz46 Qze5.
Theorem sstore_head_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low Older Above Packet KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
pose proof(proj1(proj2 Before))as(Warm & Fields).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
pose proof(proj1(proj2 Target))as Marks.
assert(Align:aligned_stack s ev rec)by exact(conj(proj1 X)(ex_intro _ _ (conj H32 Al))).
destruct(sstore_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L (proj1 Ix) (proj1 Target ev E) Before KeyGap After O BA Low Older Marks Above Reads Key Layout Fetch Call)
as((Post & Pins) & _).
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->sstore_word ev (ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t /\startup_stack t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
- destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt & Stack).
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt))) Post Fr Lo Gap Stack _).
assert(Cells:forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell.
assert(Diff:(ev+n2w i)%w<>(rec+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Off,R32 in Eq by lia;lia).
destruct Position as[Pos|Pos].
- refine(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache (ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call
(Safe i I) ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
- refine(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache (ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call
(Safe i I) ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
}
unfold child_message_links,load_table;unfold gas_cell in Pins,Cells.
rewrite (Cells 168 (or_introl eq_refl)),(Cells 176 (or_intror eq_refl)),
(Pins 152 (or_introl eq_refl)),(Pins 160 (or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qz2815.

Module Qz2816.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz20b5 Qz2100 Qz20fe Qz1a55 Qz1a48 Qz1f36 Qzd62 Qz3 Qz436 Qz191e Qz1bf Qzd8a Qzd57 Qz1ad0 Qz17 Qz2a3 Qz60f Qz1911 Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz210a Qz1f41 Qz15e6 Qz1192 Qz11da Qz160c Qz160b Qz1cb5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Import Qz2014 Qz2068 Qz2722 Qz248f Qz2430 Qz280b Qz280c Qz2541 Qz1efc Qzf0a Qzdb Qz843.
Theorem sload_head_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
pose proof(proj1(proj2 Before))as(Warm & Fields).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
destruct(sload_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) (or_intror Early) PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key (or_introl Slot) Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call Warm Fields Reads)as(Post & Pins).
destruct(readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) (or_intror Early) PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key (or_introl Slot) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(Gt & Stack & _).
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt))) Post Fr Lo Gap Stack _).
pose proof(sload_access_cells input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key Layout Fetch Call)as Cells.
unfold child_message_links,load_table;unfold gas_cell in Pins,Cells.
rewrite (Cells 168 (or_introl eq_refl)),(Cells 176 (or_intror eq_refl)),
(Pins 152 (or_introl eq_refl)),(Pins 160 (or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qz2816.

Module Qz2817.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz20b5 Qz25ef Qz20c9 Qz20fe Qz2095 Qz2726 Qz27f7 Qz1 Qz1c5 Qz1c6 Qz1205 Qzf43 Qzf Qz11d3 Qz1911 Qz1985 Qz2cd.
Import Qz2100 Qz2068 Qz2430 Qz2725 Qz20bf Qzd62 Qzdb Qz3 Qz1cad Qz437 Qz436 Qz1bf Qzd8a Qz22 Qz1c9a Qz17 Qz2a3 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1175.
Import Qz113c Qz50.
Import Qz27f8 Qz2802 Qz1d6e Qz1f41 Qzd57.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Import Qz21ae Qz1a6b Qz2803 Qz2816 Qz1a55 Qz1f41 Qz2430 Qz1a45 Qz1efc Qz2100 Qz1ad0 Qz436 Qz1830 Qz9ec Qz160b.
Definition after_sload_reads:list N:=[85;240;241;242;244;245;250;255].
Lemma sload_partition i:List.In i after_transient ->i<>84 ->List.In i after_sload_reads.
Proof. unfold after_transient,after_sload_reads;cbn[List.In];intros H Ne;assert(84<>i)by congruence;tauto. Qed.

Theorem boundary_reads_sload input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(block_key_address bs)+64<=w2n log ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_sload_reads head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_transient head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low KeyGap Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 84)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (sload_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)evm_key_name=Some(ValWord kb))by(now rewrite(f_equal (@globals 64 _) Frame:globals a=globals x)).
destruct(sload_head_reads input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low KeyGap Early Fetch Run
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)
Ka ltac:(lia) (readable_same bs tx msg fence first x a Frame Targets)
(storage_layout_frame start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix & Warm).
split;intros;assumption.
Qed.
End Qz2817.

Module Qz2818.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz20b5 Qz25ef Qz20c9 Qz20fe Qz2095 Qz2726 Qz27f7 Qz1 Qz1c5 Qz1c6 Qz1205 Qzf43 Qzf Qz11d3 Qz1911 Qz1985 Qz2cd.
Import Qz2100 Qz2068 Qz2430 Qz2725 Qz20bf Qzd62 Qzdb Qz3 Qz1cad Qz437 Qz436 Qz1bf Qzd8a Qz22 Qz1c9a Qz17 Qz2a3 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1175.
Import Qz113c Qz50.
Import Qz27f8 Qz2802 Qz1d6e Qz1f41 Qzd57.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Import Qz21ae Qz1a6b Qz2803 Qz2815 Qz2817 Qz1a55 Qz1f41 Qz2430 Qz1a45 Qz1efc Qz2100 Qz1ad0 Qz436 Qz1830 Qz9ec Qz160b.
Definition after_store_reads:list N:=[240;241;242;244;245;250;255].
Lemma store_partition i:List.In i after_sload_reads ->i<>85 ->List.In i after_store_reads.
Proof. unfold after_sload_reads,after_store_reads;cbn[List.In];intros H Ne;assert(85<>i)by congruence;tauto. Qed.

Theorem boundary_reads_store input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n pl+64<=w2n bs ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(block_key_address bs)+64<=w2n log ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_store_reads head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_sload_reads head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low Older Above Packet KeyGap Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 85)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (store_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)evm_key_name=Some(ValWord kb))by(now rewrite(f_equal (@globals 64 _) Frame:globals a=globals x)).
destruct(sstore_head_reads input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low Older Above Packet KeyGap Early Fetch Run
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)
Ka ltac:(lia) (readable_same bs tx msg fence first x a Frame Targets)
(storage_layout_frame start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix & Warm).
split;intros;assumption.
Qed.
End Qz2818.

Module Qz2819.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b5 Qz2723 Qz25ef Qz21b4 Qz21b3 Qz20fe Qz210f Qz1a55 Qz27f8 Qz2430 Qz1a6b Qz1f41 Qz21ae Qz2818 Qz1f55 Qzd62 Qz3 Qz437 Qz160b Qz436 Qz1c6 Qz22 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qz90 Qz60f Qz7e Qz5 Qz1d Qz1830.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Definition after_destruct_reads:list N:=[240;241;242;244;245;250].
Lemma destruct_partition i:List.In i after_store_reads ->i<>255 ->List.In i after_destruct_reads.
Proof. unfold after_store_reads,after_destruct_reads;cbn[List.In];intros H Ne;assert(255<>i)by congruence;tauto. Qed.

Theorem boundary_reads_destruct input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n pl+64<=w2n bs ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->lo=w2n packet+96 ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall y,Qzf43.driver_prefix head y ->enters_loop frame_guard y=true ->edge<=clock y ->banked_buffer_head start y) ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_destruct_reads head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_store_reads head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low L0 FP FB Bank Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 255)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (destruct_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & Step & Next & Frame & Exit & Tick & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & Logs & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
destruct(Bank y (Qzf43.prefix_next head x y Pr On Step) Next ltac:(lia))
as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)as Ga.
destruct(destruct_head_reads cell dir floor packet stop input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path Hit Time Funding ltac:(lia) Fetch Run After Before J (proj1(proj2 Ga))
(readable_same bs tx msg fence first x a Frame Targets)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Logs)
(storage_layout_frame start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
L0 PL O BA Low SP Nib FP FB Ga (ex_intro _ ev(ex_intro _ rec(startup_stack_frame_eq y b ev rec Exit St))))as(Ix & Warm).
split;intros;assumption.
Qed.
End Qz2819.

Module Qz281a.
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
Import Qz1b0e Qz1b0f Qz1b06 Qzdb Qz3 Qz1 Qz1ab6 Qz1ac6 Qz46 Qz1b09 Qz17 Qz13a3 Qz1b10 Qz843 Qz1b90 Qz1b0a Qz1b08 Qz4b.
Open Scope N_scope.

Theorem active_deletion_packet {F}(entry finish:state 64 F)root stack ev rec tail bs tx msg fence first key val v:
nested_frames root stack((ev,rec)::tail) ->mapped entry ->
packet_state entry ev rec tail ->reserved_chain entry bs tx msg fence first((ev,rec)::tail) ->
has_word entry(strlit "t")(load_table(memory entry)ev 136) ->
has_word entry(strlit "key")key ->FLOOKUP(locals entry)(strlit "value")=Some(Val val) ->
evaluate(function_body guestFn_htab_set,entry)=(Some(panSem.Return v),finish) ->
reserved_chain finish bs tx msg fence first((ev,rec)::tail) /\packet_state finish ev rec tail.
Proof.
intros N Me (Pk & Tf' & Sep) Cq Tl K V Set_.
pose proof Pk as(tab & keys & nodes & ord & cap & size & stride & Q136 & Re & Order & _).
pose proof(sep_instance entry ev tail tab keys nodes ord cap size stride Sep Q136 Re)as Sp'.
assert(T:has_word entry(strlit "t")tab).
{ unfold load_table in Tl;change(memory entry(ev+n2w 136)%w)with(gas_cell entry ev 136)in Tl;rewrite Q136 in Tl;exact Tl. }
destruct(ready_heap entry tab keys nodes ord cap size stride Re)as(hp & Hp & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Keep:forall x,w2n ev+88<=w2n x ->memory finish x=memory entry x).
{ intros x A;apply(deletion_step_keep entry finish tab keys nodes ord key x cap size stride val v Re Me T K V Set_);
[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;repeat split;right;lia]. }
split;[|split;[|split]].
- destruct Cq as(owns & Rt & Res).
destruct(active_set_reserve entry finish bs tx msg fence first owns ev tab keys nodes ord cap size stride key val v Rt Fe Q136 Re Order
(Res ev rec(or_introl eq_refl))Me T K V Set_)as(Rt' & Act).
eexists;split;[exact Rt'|].
intros q r'[E|I] b len Seg;[injection E as E1 E2;subst q r';exact(Act b len Seg)|].
destruct(nested_records_above _ _ _ _ _ N q r' I)as(Above & Fq).
pose proof(full_pair entry q r'(Tf' q r' I))as(tq & ok & on & oo & oc & sz & st & Pq & _ & Oq & _ & Rq104 & _).
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fq as(_ & Rq & _);change scratchEnd with 2965299200 in Rq.
assert(Rs:relocated_segment entry q b len).
{ apply(relocated_back_five entry finish q tq b len Pq).
- apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I2;apply Keep;rewrite frame_slot_offset by(cbn in I2;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I2;intuition lia.
- exact Seg. }
destruct(Res q r'(or_intror I)b len Rs)as(O & A);split;[left;exact O|exact A].
- exact(full_table_set entry finish ev rec key val v Pk Me Fe Tl K V Set_).
- exact(active_set_keeps_tail entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v hp N Tf' Hp Re Order Me T K V Sp' Set_).
- intros addr st A S H.
unfold gas_cell in A;rewrite Keep in A by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold gas_cell in Q136;rewrite Q136 in A;injection A as <-.
destruct(deletion_step entry finish tab keys nodes ord key cap size stride val v Re Me T K V Set_)as(Rf & _).
destruct(ready_stride finish tab keys nodes ord cap size stride Rf)as(S8 & Sb).
rewrite S8 in S;injection S as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
subst st.
exact(active_set_keeps_sep entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v N Tf' Re Order Me T K V Sp' Set_).
Qed.
End Qz281a.

Module Qz281b.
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
Import SourceSemantics Parameters.
Import Qz281a Qzdb Qz3 Qz1 Qz1ab6 Qz1ac6 Qz13be Qz13ce Qz46 Qz2b2 Qze5 Qzd8a Qz1c9a Qz1f2a Qz17 Qz13a3 Qz90 Qz843 Qz5 Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition frame_keys:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
(* executing_stack_state across a step that keeps every global but heap_ptr and every cell from rec up. *)
Lemma executing_stack_outer_keys {F}(s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->(w2n addr+8<=w2n rec+104 \/w2n ev<=w2n addr) ->memory t addr=memory s addr) ->
executing_stack_state s ev rec ->executing_stack_state t ev rec.
Proof.
intros (Lo & Roof & _) Gap Gk Mem ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold active_child;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite (Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold active_child in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold active_child;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Small;apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in *.
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !K by lia.
Qed.
Theorem deletion_rj {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first key val v:
nested_frames root stack((ev,rec)::tail) ->mapped s ->
rj_inv o ev rec tail l bs tx msg fence first s ->
has_word s(strlit "t")(load_table(memory s)ev 136) ->
has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val val) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return v),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N M ((Ex & Pk & Place & L) & C & Obs) Tl K V Run.
destruct(active_deletion_packet s t root stack ev rec tail bs tx msg fence first key val v N M Pk C Tl K V Run)as(Ct & Pt).
pose proof(proj1 Pk)as(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & Rec & _).
assert(T:has_word s(strlit "t")tab).
{ unfold load_table in Tl;change(memory s(ev+n2w 136)%w)with(gas_cell s ev 136)in Tl;rewrite Pub in Tl;exact Tl. }
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.

assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Ex))as(ev' & rec' & A & B & _ & H & _).
pose proof(proj1(proj2(proj1 Ex)))as Cur;rewrite Cur in B;injection B as <-;exact H. }
assert(Keep:forall p,w2n rec<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory s p).
{ intros p High Band;apply(deletion_step_keep s t tab ok on oo key p oc size stride val v R M T K V Run).
- change(w2n heap_limit)with scratchStart;lia.
- destruct Order as(Floor & O & N1 & Kt & Tab);unfold table_apart,seg_apart;lia. }
assert(Hi:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split;[exact Ct|]].
- split;[exact(executing_stack_outer_keys s t ev rec Fr Gap (htab_set_frame_keys s t _ (proj1 M) Run) Keep Ex)|].
split;[exact Pt|split;[intros base cap;rewrite !Hi by lia;exact(Place base cap)|now rewrite Hi by lia]].
- intros p H;rewrite <-(Obs p H);apply Keep.
all: destruct H as([(i & Small & ->)|Above] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia|lia].
Qed.
End Qz281b.

Module Qz281c.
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
Import Qz2264 Qz281b Qz2226 Qz101c Qzdb Qz3 Qz352 Qzd8a Qz1c9a Qz1c2b Qz17 Qz654 Qz13a3 Qz2ff Qz2e4 Qz31f Qz7e Qz843 Qz5 Qz100d Qz152 Qzda Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_site_rj {F}(o h x t:state 64 F)root stack ev rec tail l bs tx msg fence first site args body ls rt ret:
mapped h ->active_child h ev ->nested_frames root stack ((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M Ev N J At Here (vs & Args & Look & Tick) Run.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj2(proj1 J))))as(tab & ok & on & oo & oc & size & stride & Slot & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101c.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
refine(deletion_rj y t o root stack ev rec tail l bs tx msg fence first key (Word val) ret N Mu
(rj_inv_data o x y root stack ev rec tail l bs tx msg fence first N eq_refl eq_refl eq_refl J) _ K V Run).
unfold load_table;change(memory y(ev+n2w 136)%w)with(gas_cell x ev 136);rewrite Slot;exact T.
Qed.
End Qz281c.

Module Qz281d.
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
Import Qz1d6c Qz2264 Qz274e Qz2226 Qz228d Qz2260 Qz222b Qz1a44 Qz24c9 Qz24c5 Qz24c7 Qz242d Qz1f4f Qz24ca Qz1f41 Qz1f42 Qzd62 Qzdb Qz3 Qz2a5 Qz436 Qz1bf Qz46 Qz1b09 Qzd8a Qz113c Qz45b Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz843 Qz1a3 Qz5 Qz100d Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_body_buffer input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
placed_frame_buffer h ev ->placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(readable_destruct_deletion_input input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr") 22)opcode=true)by(vm_compute;reflexivity).
pose proof(full_globals_sound _ _(preserves_key_sound (strlit "frame_mem_ptr") 22)_ GL h t r (proj1(path_mapped _ _ _ _ M Hit)) Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off [24;32;40] ->gas_cell t ev off=gas_cell h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(destruct_clear_flow h t ev r lower (ev+n2w off)%w (path_mapped _ _ _ _ M Hit) Eh Fr _ ltac:(lia) _ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L (ev+n2w off)%w ltac:(lia)). }
unfold placed_frame_buffer,load_table;unfold gas_cell in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.
End Qz281d.

Module Qz281e.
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

Import Qz11aa Qz3 Qz1 Qz1cad Qz2df Qz1bf Qz113c Qz45b Qz1ca1 Qz1c9a Qz17 Qz13a3 Qz90 Qz10 Qz7e Qz50 Qz1919 Qz5 Qz1cd2 Qz1cd3 Qzc.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma destruct_chain_dispatch {F} main(start a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 255)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->
(forall h y r,reached main start (function_body(simple2_decl 255))h ->
state_frame h=state_frame a ->evaluate(function_body(simple2_decl 255),h)=(r,y) ->finish_or_error r ->
rj_inv h ev rec tail l bs tx msg fence first y /\placed_frame_buffer y ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->
rj_inv a ev rec tail l bs tx msg fence first out /\placed_frame_buffer out ev.
Proof.
intros Site Fetch M N Body Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z /\placed_frame_buffer z ev).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (I & B);split;[exact(rj_frame x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(placed_frame_buffer(state_frame y)ev);rewrite SF;exact B. }
set(en_d:=dispatch_entry a(n2w 255)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w 255)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall h y r,reached main start (function_body(simple2_decl 255))h ->
state_frame h=state_frame a ->evaluate(function_body(simple2_decl 255),h)=(r,y) ->finish_or_error r ->P y).
{ intros h y o V Eq B G.
destruct(Body h y o V Eq B G)as((X & C & Obs) & Buf).
split;[split;[exact X|split;[exact C|]]|exact Buf].
intros addr H;rewrite(Obs addr H);exact(f_equal(fun x=>memory x addr)Eq). }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z 255 _ _ ret(simple2_route 255 (or_intror(or_introl eq_refl)))(simple2_fn 255 (or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z 255 _ _ exn(simple2_route 255 (or_intror(or_introl eq_refl)))(simple2_fn 255 (or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(Pcl z u eq_refl (Transfer z _ Run eq_refl))as((Xu & Cu & Ou) & Bu).
assert(Mu:mapped u)by exact(mapped_preserved _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(caught_reserved a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(caught_handler_body u out exn(proj1 Mu)Er Handler)as(err & ls & z' & v & -> & Arg & Exc & End).
pose proof Xu as(((Evu & Curu & Emu & _) & _ & _) & _).
change(placed_frame_buffer(state_frame out)ev);rewrite End.
exact(exception_buffer (set_locals ls(dec_clock u)) z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Exc Bu).
Qed.
End Qz281e.

Module Qz281f.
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

Import Qzed7 Qz464 Qz1be Qz2226 Qz109f Qz1be5 Qz3 Qz1cad Qz46 Qz2bf Qz45b Qz1ca7 Qz1ca9 Qz1c9a Qz195d Qz1b92 Qz17 Qz946 Qzf6f Qz13a3 Qz2ff Qz48b Qz945 Qz31f Qz7e Qz50 Qz51 Qz484 Qz1233 Qz5 Qz1cd3 Qz100d Qz1a2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_chain_flow {F}(h t o:state 64 F)root stack ev rec tail l bs tx msg fence first r lower:
mapped h ->nested_frames root stack((ev,rec)::tail) ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
rj_inv o ev rec tail l bs tx msg fence first x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv o ev rec tail l bs tx msg fence first z) ->
rj_inv o ev rec tail l bs tx msg fence first h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Write J Run Good Time.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E D B;exact(rj_inv_data o x y root stack ev rec tail l bs tx msg fence first N E D B)).
refine(mapped_lexical_check opcode h Q destruct_leaf destruct_calls M (fun x y _=>Transfer x y) _ _ destruct_checked r t J Run _).
- intros q Check x r0 z At Ix Body Flow.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _).
apply orb_true_iff in Check as[Check|Sq].
+ assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz51.read_only Qz50.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r0 (lreach_code _ _ _ _ (proj1 M) At) Body)as Eq.
exact(Transfer x z Eq D Bt Ix).
+ destruct q;try discriminate Sq.
refine(rj_store_keep2 x z o root stack ev rec tail l bs tx msg fence first _ _ _ _ N Ix Body Flow).
unfold slot_write in *;destruct(frame_offset _)as[off|]eqn:E in Sq;[rewrite E|discriminate Sq].
apply andb_true_iff in Sq as[One Two];apply andb_true_iff;split;[apply orb_true_iff;right;exact One|exact Two].
- intros site f args Check Here x p ls rt r0 z L Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct Enter as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x)) z r0 (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _);exact(Transfer x z Eq D Bt Ix).
+ assert(K:stack_effect f=true \/f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund").
{ apply member_name_in in Gas;destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left|left|left|right;right|right;left];vm_compute;reflexivity. }
destruct K as[Se|[->| ->]].
* destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation opcode h root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz & Cz).
destruct(banked_stack_invocation opcode h o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_ & Oz).
exact(conj Lz(conj Cz Oz)).
* exact(slot3_invocation_rj opcode h o root stack ev rec tail l bs tx msg fence first(strlit "charge_state_gas")_ _ _ state_charge_leaves M N charge_lookup
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw charge_globals site args Here x p ls rt r0 z At Ix Enter Body Fl).
* exact(slot3_invocation_rj opcode h o root stack ev rec tail l bs tx msg fence first(strlit "credit_state_gas_refund")_ _ _[strlit "min"]M N credit_lookup
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw credit_globals site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Mask;subst f.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look (set_locals ls(dec_clock x)) z ex (proj1 Mx) Body). }
pose proof Enter as(vs & A & Lookup & _).
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as Eb;subst p.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1(proj1(proj1 Ix)))).
pose proof(masked_actual_key(set_locals ls(dec_clock x))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev _(proj1 Mx)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame x(set_locals ls(dec_clock x))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock x))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros addr[X|[X|(j & Offset & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in Offset;intuition lia);cbn in Offset;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
exact Iz.
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet Enter Body Fl)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here Enter)as Into.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Into Run Body)as Bound.
exact(Write site f args x p ls rt v z W L Here Ix Enter Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz281f.

Module Qz2820.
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
Import Qz72 Qz2a5 Qz2f4 Qz119d Qz1cb1 Qz356 Qz31a Qz316 Qz17 Qz5dd Qz78e Qz390 Qz7e Qz40a Qzc77 Qz119b Qz5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import ListNotations.
Definition query_helpers:=ext_scratch_helpers++map strlit
["u256_is_zero";"acct_is_empty";"u256_lt";"u256_sub";"acct_copy";"u256_add";"htab_item";"htab_del";"jdel";"destroy_storage";"jset";"set_account";"destroy_account";"modify_state_commit"].
Definition query_calls:=Eval vm_compute in fold_left add_arena_routine query_helpers ext_scratch_seed.
Definition query_body_ok (p:prog 64):=
arena_check query_calls p &&
forallb(fun k=>call_global_check k (enabled(checked_keys k))p)
(map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) &&
check_marks [] p &&writes_other_heap p &&excludes_site mem_init_mark after_memory_init p.

Lemma query_checks f : List.In f (map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->
match FLOOKUP guest_table f with Some(_, (p,_))=>query_body_ok p |None=>false end=true.
Proof. intros [<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.

Theorem query_globals {F}(x z:state 64 F) f args body ls rt v sp:
mapped x ->
List.In f (map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
scratch_value sp(globals x) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall low,allocated_through low(globals x) ->allocated_through low(globals z)).
Proof.
intros M Name (vs & A & L & _) Run Sp.
pose proof(query_checks f Name)as Check.
unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP guest_table f)as[[params [b sh]]|];[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold query_body_ok in Check;repeat rewrite andb_true_iff in Check.
destruct Check as((((C & G) & H) & W) & E).
set(y:=set_locals ls(dec_clock x))in *.
split.
- intros key In.
destruct(in_app_or (map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) [strlit "scratch_ptr"] key In)as[I|[<-|[]]].
+ rewrite forallb_forall in G.
exact(full_globals_sound _ _(@checked_keys_sound F _)_ (G key I) y z _ (proj1 M) Run).
+ pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) query_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
transitivity(Some(ValWord sp));[exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ C y z _ M Sp Run Logic.I)|symmetry;exact Sp].
- intros low Init;exact(returning_marked_heap_floor _ y z low v (proj1 M) H W E Init Run).
Qed.
End Qz2820.

Module Qz2821.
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
Import Qz1cb5 Qz22b1 Qz225b Qz2702 Qz242d Qz2275 Qz2222 Qz24be Qz3 Qz1 Qz436 Qz1192 Qz946 Qz60f Qz7e Qz51 Qz1a3 Qzdea Qzd6c Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem readable_getter_relocation input ctxt initial k (s t:S) key lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot getter s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->has_word s(strlit "addr")key ->readable_key bs tx msg fence first s key ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
relocation_step s t bs tx msg fence first.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\relocation_step s u bs tx msg fence first).
refine(proj2(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj (proj1 I) (relocation_frame s s bs tx msg fence first eq_refl)) _ _ _ _ Call)).
- intros u w Frame (L & Read).
exact(conj(proj1(peers_frame bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(relocation_trans s u w _ _ _ _ _ Read (relocation_frame u w _ _ _ _ _ Frame))).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Read) F.
pose proof(runtime_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
exact(conj Post (relocation_trans s u w _ _ _ _ _ Read (relocation_heap u w _ _ _ _ _ hp next F))).
- intros en last rv At Fr Ad (L & Read) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(lookup_indexes_data s en bs pl rows n bo arr tx log builder msg fence first I
(f_equal (@memory_globals _)Fr)(f_equal (@memaddrs 64 _)Fr)(f_equal (@be 64 _)Fr))as(_ & Cache & Ix).
assert(Step:relocation_step en last bs tx msg fence first).
{ destruct Key as[Key|Created].
+ assert(Mode:lookup_key en bs tx key).
{ destruct Key as[Low|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first key
(conj L(conj Cache Ix)) Low)|now left]. }
destruct(key_facts_of_lookup en bs tx key Ix Mode)as(Tx & Bl).
exact(optional_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L).
+ destruct(created_key_reads en bs tx msg fence first key
(created_key_keep s en _ _ _ _ _ _ (fun X V=>proj1(relocation_frame s en bs tx msg fence first Fr X V)) Created)
Ix)as(Tx & Bl).
exact(resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L). }
exact(conj (proj1(Step _ L)) (relocation_trans s en last _ _ _ _ _ Read Step)).
Qed.
End Qz2821.

Module Qz2822.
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
Import Qz1cb5 Qz1d6c Qz2233 Qz24c3 Qz2437 Qz24bb Qz222a Qz2821 Qz2282 Qz225b Qz24c4 Qz242d Qz2281 Qz2286 Qz2222 Qz2287 Qz1a59 Qz109f Qz3 Qz1 Qz1d59 Qz437 Qz436 Qz1bf Qz46 Qz22 Qz1ebf Qz1192 Qz17 Qz946 Qzdfe Qz13a3 Qz1aa4 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Lemma destruct_record_witness input ctxt initial k main start (h o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
reached main start frame_dispatch_call o ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,w2n rec<=w2n p ->scratchStart<=w2n p /\w2n rec<=w2n p /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
returning_witness_read_cell q x p.
Proof.
intros D boot Sys Hit U P Site Eq (N & ((Exec & Packet & Bank & Slot) & _) & _) Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(frame_dispatch_call,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(cut_dispatch_arenas boot o lower M (declaration_base _ _ _ D) U P
(reached_trans _ _ _ _ _ _ Sys Site) Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
pose proof Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct(nested_frame_geometry _ _ _ N)as(((Pf & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(proj2(proj2 Exec))as R.
destruct R as(e & r & _ & R & _ & Lo & _).
pose proof(proj1(proj2(proj1 Exec)))as Cur;rewrite Cur in R;injection R as <-.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(destruct_witness_cell input ctxt initial k h p lower D U P (reached_trans _ _ _ _ _ _ Sys Hit) Hi).
rewrite(f_equal (@globals 64 _) Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Definition destruct_queries:=List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"].
Theorem destruct_relocation input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->

forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f destruct_queries ->lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n rec<=w2n p ->memory z p=memory x p /\relocation_step x z bs tx msg fence first.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(destruct_record_witness input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(frozen_destruct_warm y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
split;[exact(Keep addr High)|].
exact(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl)
(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)).
- destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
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
split.
2:{ exact(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl)
(alive_relocation input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty))). }
exact(header_alive y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx (proj1 Ty) Tx eq_refl High Safe Call).
- destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(lookup_indexes_data x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
split.
2:{ exact(relocation_trans x c z _ _ _ _ _ (relocation_frame x c _ _ _ _ _ eq_refl)
(readable_getter_relocation input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v
D (reached_trans _ _ _ _ _ _ Visit Into) U P Tc eq_refl
(readable_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
Floor Call Bound)). }
exact(readable_getter_watch input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) Mx Tc key
(readable_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
eq_refl High Safe Call).
- destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj(Keep addr High Safe)(proj2 Cov)).
Qed.
End Qz2822.

Module Qz2823.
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
Import Qz2222 Qz1bf6 Qzdb Qz46 Qze5 Qz1b09 Qz1cb1 Qz1c9a Qz13a3 Qz90 Qz1b03 Qz40a Qz1b90 Qz1b0a Qz5 Qz67b Qz1b17 Qz1b08.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem relocation_invariant {F}(en z o:state 64 F)root stack ev rec tail l bs tx msg fence first (sp:word 64):
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->
memaddrs z=memaddrs en ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals en)k) ->
(forall low,allocated_through low(globals en) ->allocated_through low(globals z)) ->
w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory z a=memory en a) ->
relocation_step en z bs tx msg fence first ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx & (owns & Rt & Res) & Ox) Dom Gk Grow SpRec High Step.
destruct(Step owns Rt)as(ROz & Keep).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->contained_word b len a ->memory z a=memory en a)
by(intros b len a Ob Mb Cw;exact(Keep b len Ob Mb a Cw)).
pose proof Lx as(Sx & Px & _).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->frame_record p /\w2n sp<=w2n r /\pair_packet en p r).
{ intros p r[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(full_pair en ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,gas_cell en p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite T in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & E);lia. }
destruct(packet_hp en ev rec tail Px)as(hp & Hp).
split.
- apply(xinv_high_update en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+ exact Grow.
+ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
* destruct(packet_heap_reserved en ev rec hp a(full_pair en ev rec Act)Fe Hp A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists owns;split;[exact ROz|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:gas_cell en p 136=panSem.Word tab)by(unfold gas_cell in *;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(relocated_back_five en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob & Mb);exact(conj Ob Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qz2823.

Module Qz2824.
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
Import Qz1d6c Qz2820 Qz2822 Qz242d Qz2823 Qz3 Qz436 Qz1bf Qz1c9a Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz50 Qz5 Qz1181 Qz100d Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_query_rj input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->

forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f destruct_queries ->lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv o ev rec tail l bs tx msg fence first x ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound J.
pose proof(destruct_relocation input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound)as Keep.
destruct(proj1(proj2(proj1(proj1 J))))as(base & cap & sp & _ & _ & Sp & Le & _).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Hit)(lreach_reached _ _ _ _ At))as Mx.
destruct(query_globals x z f args body ls rt v sp Mx Name En Call Sp)as(Keys & Grow).
exact(relocation_invariant x z o root stack ev rec tail l bs tx msg fence first rec
(proj1 Bo) J (proj1(evaluate_invariants _ _ _ _ Call)) Keys Grow (N.le_refl _)
(fun p H=>proj1(Keep p H))(proj2(Keep rec(N.le_refl _)))).
Qed.
End Qz2824.

Module Qz2825.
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
Import Qz1d6c Qz281c Qz281d Qz281e Qz281f Qz2824 Qz2822 Qz1a44 Qz242d Qz1f4f Qz1f41 Qz1f42 Qzd62 Qz3 Qz1cad Qz436 Qz1bf Qzd8a Qz113c Qz1c9a Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz50 Qz5 Qz100d Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_chain_ready input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
rj_inv s ev rec tail l bs tx msg fence first x ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv s ev rec tail l bs tx msg fence first z) ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Emit t Call.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
pose proof(proj1 B)as N.
refine(destruct_chain_dispatch main start s t root stack ev rec tail l bs tx msg fence first Site Fetch
(path_mapped _ _ _ _ M Site) N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(reached_return_time _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(destruct_body_buffer input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log h y r Hit Eq Run Flow Low _).
change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(destruct_chain_flow h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _
(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq (proj1(proj2 B))) Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(destruct_query_rj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4: exact(Q ltac:(cbn[Qz2822.destruct_queries map In];auto) At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(deletion_site_rj s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X & C & Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.
End Qz2825.

Module Qz2826.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b62 Qz21e7 Qz5dc Qz1250 Qzdb Qz3 Qz2f5 Qz1b64 Qz1b63 Qz2f4 Qz352 Qz46 Qze5 Qz1b09 Qzd8a Qz1b1a Qz17 Qz1adc Qz1b00 Qz2ff Qz78e Qz10a8 Qz19d Qz31f Qz7e Qz40a Qz5 Qz1afc Qz1d Qz162 Qz4b.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.

Theorem emitter_protected_packet input ctxt s0 k en t ev rec hp rv (P:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->full_packet en ev rec ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(ev+n2w 88)%w ->owned_merge_log en ev P ->
(forall a,owned_packet_cell en ev a ->P a \/scratchStart<=w2n a) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
full_packet t ev rec /\forall a,P a ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Range P88 Layout Owned Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
split;[|intros;rewrite Mem;reflexivity].
apply(full_packet_frame en t ev rec Pk(mapped_addrs en t Me(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0081.Qz1b64.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0081.Qz1b64.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0081.Qz1b64.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Here:calls_here ProofBatch0081.Qz1b64.log_site(strlit "log_append")ProofBatch0081.Qz1b64.log_args)by(split;reflexivity).
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(emitter_prefix_scratch input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).

assert(Px:owned_merge_log x ev P).
{ pose proof Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold gas_cell;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold vector_words,gas_cell;repeat split;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0081.Qz1b64.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0081.Qz1b64.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p)
by(intros p I;specialize(Range p I);lia).
destruct(append_scratch_protected (set_locals ls(dec_clock x)) z ev entry h v P Mx Fr Ptr
(proj2 Bound) Band P88 Px Name Log Ex)as(_ & K).
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
assert(Whole:forall a,P a ->memory t a=memory en a).
{ intros a A;destruct(Range a A)as[Lo|High].
- refine(emitter_older_word input ctxt s0 k en t ev hp rv a D M Enter Fr Ev H Hi Lo _ Run).
destruct Layout as(ld & data & n & cap & Slot & Vec & Low & Gap & Pos & Fit & End & Sep).
exists ld,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
intros p [->| ->];apply Sep;assumption.
- rewrite Mem,K by exact A;exact(Keep a High). }
split;[|exact Whole].
assert(Active:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;destruct(Owned a A)as[I|High];[|exact(Keep a High)].
pose proof(Whole a I)as W;rewrite Mem,K in W by exact I;exact W. }
pose proof(full_log_append(set_locals ls(dec_clock x)) z ev rec entry h v Active Mx Fr Ptr (proj2 Bound) Name Log Ex)as Pz.

apply(full_packet_frame z t ev rec Pz(mapped_addrs z t(mapped_preserved _ _ _ _ Ex Mx)(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
Qed.
End Qz2826.

Module Qz2827.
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
Import Base Classical.
Import Qz21e5 Qz2826 Qz1bf6 Qzdb Qz3 Qz2a5 Qz1afd Qz13d6 Qz46 Qz1b09 Qz1c9a Qz1c17 Qz1c14 Qz17 Qz13a3 Qz1adc Qz1b00 Qz2ff Qz7e Qz40a Qz1b90 Qz1b0a Qzf0b Qz5 Qz1d Qz1b17 Qz162 Qz1b08 Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Theorem emitter_chain input ctxt s0 k s t o root stack ev rec tail l bs tx msg fence first rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log)s ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
(forall hp owns,runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
append_slot_apart s s ev hp bs tx msg owns tail) ->
evaluate(function_body guestFn_emit_transfer_log,s)=(Some(panSem.Return rv),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros D start Map Enter N ((Sx & Px & Plx & L88) & (owns & Ren & Res) & Obs) Slots Run.
pose proof(path_mapped _ _ _ _ Map Enter)as M.
pose proof Ren as(cursor & _ & _ & _ & Hc & Ac & Lim & _).
pose proof(Slots cursor owns Ren Hc)as Apart.
pose proof Px as Pen.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Sx)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act & Tl & Asep).
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
change(w2n heap_limit)with scratchStart in Lim.
pose proof(heap_frozen_below s cursor bs tx msg fence first owns ev rec tail Ren Hc Pen)as Below.
set(P:=append_keep s s ev rec tab cursor bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off & O & ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(deletion_log_band s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:owned_merge_log s ev P)by exact(append_big_owned s s ev rec tail cursor bs tx msg fence first owns tab Fe Rlo Ren Hc Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n heap_limit)in Lim.
assert(Owned:forall a,owned_packet_cell s ev a ->P a \/scratchStart<=w2n a).
{ intros a [(tb & T & Del)|(ld & L & i & I & ->)].
- rewrite P136 in T;injection T as <-;left;left;exact Del.
- destruct Own as(ld' & data & n & cap & Slot & Vec & Low & Gap' & _).
rewrite L in Slot;injection Slot as <-;right;rewrite frame_slot_offset by(pose proof(w2n_lt ev);cbn in I;lia);lia. }
destruct(emitter_protected_packet input ctxt s0 k s t ev rec cursor rv P D Map Enter Fe
(proj1(proj1 Sx)) Hc Lim Act Band P88 Hbig Owned Run)as(Final & Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall name,List.In name append_kept_keys ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ assert(Ok:forallb(fun key=>call_global_check key (preserves_key key 12)(function_body guestFn_emit_transfer_log))append_kept_keys=true)
by(vm_compute;reflexivity).
rewrite forallb_forall in Ok;intros name I;exact(full_globals_sound _ _ (preserves_key_sound name 12) _ (Ok name I) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
destruct(transfer_log_frontier s t _ cursor rv (or_introl eq_refl) M Hc Ac Lim Run)as(stop & Hst & Ast & Lo1 & Hi1).
assert(Grow:forall low,allocated_through low(globals s) ->allocated_through low(globals t)).
{ intros low(h & Hh & L1 & U1);exists stop;split;[exact Hst|unfold heap_ptr_at in Hc;rewrite Hc in Hh;injection Hh as <-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,gas_cell s pp 136=panSem.Word tp ->
memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as <-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(full_pair s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _ & Oq & _ & Rq & _).
rewrite T in Q136;injection Q136 as <-.
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roofq & _);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[split;[|split;[split;[|split]|split]]|].
- apply(executing_stack_keys s t ev rec Fe Gap);[intros key I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact Final.
- intros pp q I;apply(full_packet_frame s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
destruct(packet_hp s ev rec tail Px)as(hps & Hps).
pose proof(full_pair s pp q(Tl pp q I))as(tq0 & ok0 & on0 & oo0 & oc0 & sz0 & st0 & Q0 & _ & Oq0 & _ & Rq0 & _).
pose proof Oq0 as(Q01 & Q02 & Q03 & Q04 & Q05).
pose proof Hps as Hq;unfold heap_ptr_at in Hq,Hc;rewrite Hc in Hq;injection Hq as <-.
destruct(active_cell_shape_hp s pp q cursor a(full_pair s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+ destruct(packet_heap_reserved s pp q cursor a(full_pair s pp q(Tl pp q I))Frq Hps A X)as(b & len & Rs & Cw).
apply Keep;right;right;left;right;exists pp,q,b,len;exact(conj I(conj Rs Cw)).
+ apply Kev;lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:gas_cell s ev 136=panSem.Word tb)by(unfold gas_cell in *;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as <-.
assert(Hdr:forall i,i<88 ->gas_cell t tab i=gas_cell s tab i).
{ intros i I0;unfold gas_cell;apply Keep;left;right;right;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(clear_transfer s t tab sd a Hdr).
assert(T8:gas_cell s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(full_pair s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136 & Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(relocated_back_five s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold gas_cell in *;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold gas_cell in *;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split.
+ refine(chain_from_entry s t cursor stop bs tx msg fence first ((ev,rec)::tail) owns Ren Res
(tail_full_push s ev rec tail Act Tl) Hc Hst Ast (conj Lo1 Hi1) _ _ Dom Be _ Kfive).
* apply Kg;cbn;tauto.
* apply Kg;cbn;tauto.
* intros a A;apply Keep;right;right;left;left;exact A.
+ intros a H;rewrite <-(Obs a H);destruct H as([A|A] & _);[apply Keep;right;left;exact A|apply Kev;lia].
Qed.
End Qz2827.

Module Qz2828.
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
Import Qz221b Qz20b8 Qz2222 Qz1f4f Qz46 Qz1c9a Qz1c17 Qz13a3 Qz1b10 Qz1b90 Qzf0b Qz5 Qz162 Qz1b08.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Lemma emitter_slots {F}(s x:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->packet_state s ev rec tail ->
rj_inv s ev rec tail l bs tx msg fence first x ->
reserved_log s bs tx msg fence first ev ->log_tail_apart s ev tail ->
relocation_step s x bs tx msg fence first ->log_header_frame s x ev ->
forall hp owns,runtime_tables_owning x bs tx msg fence first owns ->heap_ptr_at x hp ->
append_slot_apart x x ev hp bs tx msg owns tail.
Proof.
intros N (_ & Tl & _) ((_ & Px & _ & L) & _ & Obs) Res Apart Step (Pub & Words) hp owns Rt H.
assert(Rx:reserved_log x bs tx msg fence first ev).
{ intros q data cap Slot Data Cap Small Low.
rewrite Pub in Slot;rewrite (Words q Slot 0 ltac:(cbn;auto))in Data;rewrite (Words q Slot 16 ltac:(cbn;auto))in Cap.
destruct(Res q data cap Slot Data Cap Small Low)as(G & own & T & O).
exact(conj G(ex_intro _ own(conj(proj1(Step own T))O))). }
assert(Ax:log_tail_apart x ev tail).
{ intros q data cap Slot Data Cap Small Low p r base len I Seg.
rewrite Pub in Slot;rewrite (Words q Slot 0 ltac:(cbn;auto))in Data;rewrite (Words q Slot 16 ltac:(cbn;auto))in Cap.
apply(Apart q data cap Slot Data Cap Small Low p r base len I).
destruct(nested_records_above _ _ _ _ _ N p r I)as(High & Fr).
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(Tl p r I)as(tab & ok & on & oo & oc & size & stride & T & _ & (O1 & O2 & O3 & O4 & O5) & _ & B & _).
assert(Keep:forall a,w2n ev+280<=w2n a ->memory x a=memory s a).
{ intros a A;apply Obs;split;[now right|intro E;rewrite E in A;rewrite frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia]. }
refine(relocated_back_five s x p tab base len T _ _ Seg).
- apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
pose proof Rt as(h & _ & _ & _ & Top & _ & Limit & _).
unfold heap_ptr_at in Top;pose proof H as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
destruct(reserved_frozen_log x ev rec tail l bs tx msg fence first hp owns Px L Rx Ax Rt H Limit)
as(d & n & c & _ & _ & (Data & _ & Cap) & Pos & _ & _ & _ & End & Clear).
pose proof(proj1 Px)as Act.
intros l0 data count cap Slot (D & _ & C) Fit Low.
rewrite L in Slot;injection Slot as <-.
rewrite Data in D;injection D as <-.
rewrite Cap in C;injection C as Eq.
assert(Small:cap<dimword 64 /\c<dimword 64)by(pose proof(w2n_lt l);lia).
rewrite !N.mod_small in Eq by lia;subst cap.
split.
- destruct Act as(tab & keys & nodes & ord & max & size & stride & _ & _ & _ & _ & _ & _ & Cl).
destruct(proj2(Cl l d c L Data Cap (proj2 Small))Low (c-1)ltac:(lia))as((cursor & _ & Bound & Bounded) & _).
change(w2n cursor<=scratchStart)in Bounded;lia.
- intros a A;exact(proj2(Clear a A)).
Qed.
End Qz2828.

Module Qz2829.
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
Import Qz1d6c Qz2825 Qz2260 Qz257f Qz2827 Qz2828 Qz222b Qz1a44 Qz20b8 Qz24c5 Qz242d Qz2222 Qz1f4f Qz1f41 Qz1f42 Qz109f Qzd62 Qz3 Qz1cad Qz436 Qz1bf Qz113c Qz22 Qz1c9a Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz100d Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_chain_complete input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
log_tail_apart s ev tail ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Apart t Call.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
pose proof(proj1 B)as N.
refine(destruct_chain_ready input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b site args lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(watch_header s x ev l (proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Hit)(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
exact(emitter_chain input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v
D Map (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) N
(rj_frame x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)
(emitter_slots s y root stack ev rec tail l bs tx msg fence first N (proj1(proj2 X))
(rj_frame x y s root stack ev rec tail l bs tx msg fence first N eq_refl J) Log Apart
(relocation_trans s x y _ _ _ _ _ Rel (relocation_frame x y _ _ _ _ _ eq_refl)) Header) Run).
Qed.
End Qz2829.

Module Qz282a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz20b5 Qz2829 Qz2565 Qz2723 Qz2589 Qz20b8 Qz21b4 Qz21b3 Qz20fe Qz27f6 Qz2063 Qz1a55 Qz2430 Qz1a6b Qz2727 Qz1f58 Qz1f41 Qz21ae Qz1f55 Qzd62 Qz3 Qz437 Qz160b Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz22 Qz13c1 Qz1ba9 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz1a3 Qz5 Qz1d Qzc Qz9ec Qz1830.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Lemma destruct_packet_iteration input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
readable_launcher bs tx msg fence first x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_conflict (dec_clock x) ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cleanup_step (dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 255)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(shrinking_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Past))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.

pose proof(declaration_base guestAst _ s0 D)as Base.
assert(FromHead:reached driver head frame_dispatch_call en).
{ refine(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint)as Je.
pose proof(readable_same bs tx msg fence first x en eq_refl Targets)as Ready.

pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)as Good.
pose proof(proj1(proj2 Ge))as Orders.
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
pose proof Je as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
set(builder:=BuilderKeyBuffer buf).
assert(B:bal_inv en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en)
by exact(conj N(conj J(conj(conj(proj1(proj1(proj1 J))) L)Ix))).
assert(Apart:log_tail_apart en ev tail).
{ intros q data cap Q Data Cap Small LowD p r b len I Seg;apply NNPP;intro Bad.
apply Clear;exists ev,rec,tail;split;[exact Cs|].
exists q,data,cap,p,r,b,len;exact(conj Q(conj Data(conj Cap(conj Small(conj LowD(conj I(conj Seg Bad))))))). }
pose proof(proj1 Ready ev E)as Loc.
pose proof(proj1(proj2 Ready))as Marks.
destruct(destruct_chain_complete input ctxt s0 k main sys en start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P (path_mapped _ _ _ _ M Sys) Here Fetch B Loc Order ltac:(lia) TimeSys Len Orders Marks
(proj1(proj1 Good)ev E) Buf Apart u Call)as(Post & PlacedU).
split;[exact(conj Post PlacedU)|split].
- refine(destruct_head_reads cell dir floor packet stop input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path FromHead TimeSys _ ltac:(lia) Fetch Call After Before Je Orders Ready Good Len
L0 PL O BA Low SP Nib FP FB Ge (ex_intro _ ev(ex_intro _ rec(proj1(proj1(proj1 Post)))))).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- right;intros items Rows.
pose proof(destruct_layout_preserved en bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys u lower root stack ev rec tail l aa ak D Sys Here U P TimeSys ltac:(lia) Before After Orders Marks Good Len
B Loc Order Fetch Call)as Advance.
destruct(destruct_common_rows en bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Len Good E)
as(ws & item & initial & Placed & (Gap0 & Safe) & Live0 & Prefix).
destruct(floored_rows_meet en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial items Live0 Rows)
as(kept & Common & Sub).
exists kept;split;[|intros q I;exact(proj2(Sub q I))].
refine(proj1(Advance ws item kept Placed (conj _ (fun parent A q I=>Safe parent A q (proj1(Sub q I)))) Common Prefix)).
intros b len d width I Sg;refine(Gap0 b len d width _ Sg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg2)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg2).
Qed.
End Qz282a.

Module Qz282b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz20b5 Qz20fe Qz2063 Qz2068 Qz2430 Qz253d Qz2725 Qz2727 Qz2726 Qz20c7 Qz1f41 Qz21ae Qz1f55 Qzd62 Qzdb Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz113c Qz22 Qz13c1 Qz1ba9 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz50 Qz1a3 Qz5 Qz1d Qzc Qz1175.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Lemma resident_self_packet input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cleanup_step (dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Read Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Ix0 & W0 & _).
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

pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Ren.
destruct(proj1 Ren ev E)as(cm & target & Msg & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fen:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame x en tx Fields);intros;reflexivity. }
split.
{ refine(simple_packet_dispatch main sys en u root stack ev rec tail l 71 bs tx msg fence first (or_introl eq_refl)
Here Fetch (path_mapped _ _ _ _ M Site) N _ Call).
intros h z r0 SiteH Eq Run Good.
destruct(bal_inv_frame en en h root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak Eq
(conj N(conj J(conj(conj (proj1(proj1(proj1 J))) L)Ix))))as(_ & (X & R0 & _) & (_ & Lh) & Ih).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Fh:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame en h tx Fen);intros spec I;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory en). }
destruct(proj1(readable_same bs tx msg fence first en h Eq Ren)ev (proj1(proj1(proj1 X))))
as(ch & tgt & PtrH & TgtH & Kh & Ph).
assert(Lh0:w2n ch+40<=scratchStart \/w2n ev+280<=w2n(ch+n2w 32)%w).
{ destruct Ph as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
destruct(resident_self_reads input ctxt s0 k sys h z r0 lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ch tgt
D Sys SiteH U P TimeSys Floor Order N Lh0 PtrH TgtH Fh Kh
(conj Bh(conj(conj X(conj R0(fun _ _=>eq_refl)))(conj Ih(ex_intro _ aa(ex_intro _ ak Lh))))) Run Good)as(By & Jy & _).
exact(conj Jy By). }
split.
{ assert(Reach:reached driver head frame_dispatch_call en).
{ refine(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w G Pos Tick)). }
refine(self_read_site input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Path Reach U P TimeSys Floor Order Fen Ren _ _ Fetch Call).
- exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- exact(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl (conj Ix0 W0)). }
right;intros items Rows.
destruct(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)
as(ws & item & _ & Work & _ & _ & _ & Prefix & _).
exact(proj2(readable_self_dispatch_rows input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak first (n2w 0) address lo items ws item kb
D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt TK Fen Lo J Ix L Work Prefix Rows Fetch Call)).
Qed.
End Qz282b.

Module Qz282c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b5 Qz21b3 Qz20fe Qz2097 Qz27f6 Qz2063 Qz27f8 Qz2430 Qz282b Qz1f41 Qz1f55 Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd57 Qzf43 Qzf Qz2a3 Qz2c4 Qz90 Qz60f Qz10 Qz1911 Qz7e Qz5 Qz190e Qz1d Qzc Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition boundary_writer (codes:list N) (s t:S) j:Prop:=
cleanup_step s t j \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\
(List.In(w2n b)codes \/160<=w2n b<=164 /\log_conflict s)).

Definition boundary_writes (codes:list N):Prop:=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut ->
metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->
boundary_writer codes (dec_clock x)y j ->Head y /\banked_buffer_head start y.

Theorem boundary_writes_self input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
transaction_fields_after_record x tx /\readable_launcher bs tx msg fence first x /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_writes after_self_reads ->packet_at_cut start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Rest] & _)]|(NC & pc & b & Pc & Fetch & NE & NS & Bad)].
- apply Step;now left.
- pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields & Targets & kb & Layout).
unfold w2w in Fetch;rewrite <-Byte in Fetch.
rewrite Eq in *.
exact(resident_self_packet input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo
D U P Sys Path Time Floor Before After Pr On Run ltac:(lia) Sep Bank W Le Strict Prior Credit Fields Targets Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl Rest))))) ].
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Boundary.
End Qz282c.

Module Qz282d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b5 Qz282a Qz2819 Qz21b3 Qz20fe Qz2097 Qz27f6 Qz2063 Qz1a55 Qz2430 Qz1f41 Qz2818 Qz282c Qz1f55 Qz3 Qz160b Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd57 Qzf43 Qzf Qz2a3 Qz2c4 Qz90 Qz60f Qz10 Qz1911 Qz7e Qz5 Qz190e Qz1d Qzc Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition activation_writer (codes:list N) (s t:S) j:Prop:=
cleanup_step s t j \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\
(List.In(w2n b)codes \/(160<=w2n b<=164 \/w2n b=255) /\log_conflict s)).

Definition activation_writes (codes:list N):Prop:=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut ->
metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->
activation_writer codes (dec_clock x)y j ->Head y /\banked_buffer_head start y.

End Boundary.

Theorem boundary_writes_destruct start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
activation_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_destruct_reads ->
boundary_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_store_reads.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After L0 FP FB Le Prior Credit Snap PL Other.
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|[Range Conflict]])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)255)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(destruct_partition _ Byte No))))))]. }
destruct(classic(log_conflict (dec_clock x)))as[Bad|Clear].
{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_intror Code)Bad))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx & Targets & Pack & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(destruct_packet_iteration input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia) Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_introl Range)Conflict))))))].
Qed.
End Qz282d.

Module Qz282e.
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
Import Qz1cba Qz21b1 Qz21b0 Qz20fc Qz1f4f Qz1f39 Qz1f52 Qz1b90 Qzf0b Qz9fd Qz162.
Open Scope N_scope.
Import ListNotations.

Import Qz25bf Qz230d Qz25be Qz2e3 Qz1b0a Qz67b.

Lemma saved_parent_index (p r top:word 64) tail:
List.In (p,r) tail ->exists child,List.In (child,p)(saved_pairs top tail).
Proof.
revert top;induction tail as[|(q,u) rest IH];intros top I;[contradiction|].
destruct I as[E|I].
- injection E as <- <-;exists top;now left.
- destruct(IH u I)as(child & J);exists child;now right.
Qed.

(* Suspended frames retain the same cache exclusion as the active
   frame. Each is named by the continuation immediately below it. *)
Lemma chain_cache_gap (s:state 64 HostMemory.HostMemory) ev rec tail bs pl tx msg fence first ws item:
current_chain s ev rec tail ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
live_cache s ws item ->cache_locations pl bs msg item ->
~parked_cache_overlap s ev msg ->suspended_clear s msg ->
forall p r,List.In (p,r)((ev,rec)::tail) ->apart_from(relocated_segment s p)item.
Proof.
intros C (owned & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & Own) Cache Loc Active Clear p r I.
assert(No:~parked_cache_overlap s p msg).
{ destruct I as[E|J].
- injection E as <- <-;exact Active.
- destruct(saved_parent_index p r rec tail J)as(child & Edge).
intro Bad;apply(Clear child p);[exists ev,rec,tail;auto|now left]. }
intros b len c k Sel Seg.
pose proof(proj2(Own p r I b len Sel))as Above.
destruct(Loc c k Seg)as[(_ & End)|High];[right;lia|].
apply NNPP;intro Bad;apply No;exists ws,item,b,len,c,k;split;[exact Cache|split;[now left|auto]].
Qed.
End Qz282e.

Module Qz282f.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qzf61 Qzdb Qz950 Qz843 Qz2061 Qz13d2 Qz13cd Qz1f52 Qz150 Qz46 Qz1c5 Qz1c6 Qz2e3 Qzd8a Qzf43 Qzf Qz1100 Qz13a3 Qz2c4 Qz1c3f Qz1b10 Qz50 Qz84d Qz2cd Qz2db Qz1b08.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition saved_mark (s:S) r:Prop:=
gas_cell s r 16=panSem.Word(n2w 0) \/
w2n(load_table(memory s)r 48)<=w2n(load_table(memory s)r 8).

Definition saved_marks (s:S)(fs:list(word 64*word 64)):Prop:=
forall p r,List.In(p,r)fs -> saved_mark s r.

Lemma nested_record_room root stack fs:
nested_frames root stack fs -> forall p r,List.In(p,r)fs ->w2n r+104<=dimword 64.
Proof.
intros N;induction N;intros p r [Eq|I].
- injection Eq as <- <-;pose proof(w2n_lt ev);lia.
- contradiction.
- injection Eq as <- <-;pose proof(w2n_lt child);lia.
- exact(IHN p r I).
Qed.

Lemma nested_mark_transport (s t:S) ev rec tail root stack:
nested_frames root stack ((ev,rec)::tail) ->observed_equal s t ev rec ->
saved_marks s ((ev,rec)::tail) ->saved_marks t ((ev,rec)::tail).
Proof.
intros N Obs Old p r I.
pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(Band:record_band ev rec r).
{ destruct I as[Eq|I];[injection Eq as <- <-;now left|].
right;split;[exact(proj1(nested_records_above _ _ _ _ _ N p r I))|].
exact(nested_record_room _ _ _ N p r (or_intror I)). }
assert(K:forall i,i<64 ->i<>32 ->memory t(r+n2w i)%w=memory s(r+n2w i)%w).
{ intros i B D;exact(Obs _(band_observes_link ev rec r i Gap Band B D)). }
unfold saved_mark,gas_cell,load_table;rewrite !K by lia;exact(Old p r I).
Qed.

Lemma saved_mark_bound (s:S) r parent prev kind m:
saved_mark s r ->frame_link s r parent prev kind m ->kind<>n2w 0 ->
w2n(load_table(memory s)r 48)<=w2n prev.
Proof.
intros [Bad|Bound] (_ & V & K & _) NZ.
- rewrite K in Bad;injection Bad as Eq;contradiction.
- change(w2n(load_table(memory s)r 48)<=w2n(theWord(gas_cell s r 8)))in Bound.
rewrite V in Bound;exact Bound.
Qed.
End Qz282f.

Module Qz2830.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz282e Qz27f6 Qz2430 Qz254c Qz230d Qz1f52 Qz2e3 Qz1b90 Qz5 Qz162.
Import Qz282f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The allocation interval of each younger frame starts beyond all
   still-live heap buffers of its callers. Scratch buffers do not enter
   this comparison. *)
Fixpoint packets_ordered (s:S)(frames:list(word 64*word 64)):Prop:=
match frames with
| []=>True
| (ev,_)::tail => packets_ordered s tail /\
forall b len,packet_allocations s ev b len ->
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n b
end.

Definition ordered_head (s:S):Prop:=forall ev rec tail,current_chain s ev rec tail ->
packets_ordered s ((ev,rec)::tail) /\saved_marks s ((ev,rec)::tail).

Lemma ordered_no_conflict s:ordered_head s ->~log_conflict s.
Proof.
intros O (ev & rec & tail & Chain & l & data & cap & p & r & b & len & Slot & D & C & Small & Low & I & Rel & Bad).
apply Bad;right;refine(proj2(proj1(O ev rec tail Chain)) data (8*cap) _ p r I b len (or_introl Rel)).
right;exists l,cap;auto 6.
Qed.

Lemma packets_ordered_back s t frames:
packets_ordered s frames ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
packets_ordered t frames.
Proof.
induction frames as[|[ev rec] tail IH];[auto|].
intros(Old & Before)Back;split.
- apply IH;[exact Old|intros p r I;exact(Back p r (or_intror I))].
- intros b len A p r I a n B.
exact(Before b len (Back ev rec (or_introl eq_refl) b len A) p r I a n (Back p r (or_intror I) a n B)).
Qed.

Definition packets_below (s:S)(tail:list(word 64*word 64))(hp:word 64):Prop:=
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n hp.

Lemma parked_below s ev rec tail bs tx msg fence first hp:
current_chain s ev rec tail ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
packets_below s tail hp.
Proof.
intros Chain Target C Ptr p prev I a n Item.
destruct(saved_parent_index p prev rec tail I)as(ch & J).
assert(Edge:parked_edge s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target)) ch p Edge))))as LogP.
assert(Single:reserved_chain s bs tx msg fence first [(p,prev)]).
{ destruct C as(owns & Rt & All);exists owns;split;[exact Rt|].
intros q r [Eq|Bad];[injection Eq as <- <-;exact(All p prev (or_intror I))|contradiction]. }
pose proof(reserve_active_packet s bs tx msg fence first p prev [] Single LogP)as RX.
destruct RX as(h & _ & _ & _ & Top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
unfold heap_ptr_at in Ptr,Top;rewrite Ptr in Top;injection Top as <-.
exact(proj2(proj2(Bound a n Item))).
Qed.

Lemma ordered_advance s t ev rec tail hp:
packets_ordered s ((ev,rec)::tail) ->packets_below s tail hp ->
(forall p r,List.In(p,r)tail ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
packets_ordered t ((ev,rec)::tail).
Proof.
intros(Older & Before)Below Back Advance;split;[exact(packets_ordered_back s t tail Older Back)|].
intros b len Alloc p r I a n Other.
specialize(Back p r I a n Other).
destruct(Advance b len Alloc)as[Old|New];[exact(Before b len Old p r I a n Back)|exact(N.le_trans _ _ _ (Below p r I a n Back) New)].
Qed.
End Qz2830.

Module Qz2831.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qzf61 Qz2830 Qz2061 Qz13d2 Qz13cd Qz1f52 Qz150 Qz46 Qz1c5 Qz1c6 Qz2e3 Qzd8a Qzf43 Qzf Qz1100 Qz13a3 Qz2c4 Qz1c3f Qz1b10 Qz50 Qz84d Qz2cd Qz2db Qz1b08.
Import Qz282f.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordered_push (s t:S) ev rec tail root stack child fresh kind msg:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->
active_child t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->
saved_mark t fresh ->kind<>n2w 0 ->frame_link t fresh ev rec kind msg ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
(forall b len,~packet_allocations t child b len) ->ordered_head t.
Proof.
intros C N (_ & Full & _) Old Et Ct Mark NZ Link Obs Parent Empty e top rest (E & R & Chain).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t child fresh _ (spill_child t child fresh ev rec kind msg _ NZ Link Sp) _ Chain)as Eq.
injection Eq as <-.
split.
2:{ intros p r [Pair|I].
- injection Pair as <- <-;exact Mark.
- exact(nested_mark_transport s t ev rec tail root stack N Obs (proj2(Old ev rec tail C)) p r I). }
split;[|intros b len A;exfalso;exact(Empty b len A)].
apply(packets_ordered_back s t _ (proj1(Old ev rec tail C))).
intros p r [Pair|I].
- injection Pair as <- <-;exact Parent.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)).
Qed.

Lemma ordered_root head n:reflected_potential 1 head=Some n ->ordered_head (initial_frames head).
Proof.
intros Meter ev top tail (A & B & Ch).
destruct(singleton_meter_structure head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root(initial_frames head)e r Tag))as Eq.
injection Eq as ->;split.
2:{ intros p q [Pair|I];[injection Pair as <- <-;now left|contradiction]. }
split;[exact I|intros b len A0 p prev []].
Qed.

Definition order_transition head (cut:N) (Valid:S->Prop):Prop:=
forall a b,Qzf43.driver_prefix head a ->enters_loop frame_guard a=true ->
evaluate(frame_iteration,dec_clock a)=(None,b) ->enters_loop frame_guard b=true ->
cut<clock b ->Valid a ->Valid b ->ordered_head a ->ordered_head b.

Lemma ordered_history head cut (Valid:S->Prop) n:
reflected_potential 1 head=Some n ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Valid x) ->
order_transition head cut Valid ->
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->ordered_head x.
Proof.
intros Meter Prior Step x Trace;induction Trace as[|a b P IH On Iter];intros Next After.
- exact(ordered_root head n Meter).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
exact(Step a b P On Iter Next After (Prior a P On ltac:(lia))
(Prior b (Qzf43.prefix_next head a b P On Iter) Next After)(IH On ltac:(lia))).
Qed.

Lemma ordered_frame (s t:S):state_frame t=state_frame s ->ordered_head s ->ordered_head t.
Proof.
intros Frame Old ev rec tail (E & R & Ch).
assert(C:current_chain s ev rec tail).
{ rewrite(f_equal (@globals 64 _) Frame:globals t=globals s)in E,R.
exact(conj E(conj R(spill_chain_memory t s ev rec _ (eq_sym (f_equal (@memory 64 _)Frame)) Ch))). }
split.
2:{ unfold saved_marks,saved_mark,Qzdb.gas_cell;rewrite(f_equal (@memory 64 _)Frame:memory t=memory s);exact(proj2(Old ev rec tail C)). }
apply(packets_ordered_back s t _ (proj1(Old ev rec tail C))).
intros p r I b len.
change(packet_allocations (state_frame t) p b len ->packet_allocations (state_frame s) p b len).
now rewrite Frame.
Qed.
End Qz2831.

Module Qz2832.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1c53 Qz2830 Qz2061 Qz2430 Qz13d2 Qz13cd Qz1f52 Qz46 Qz1b09 Qz2e3 Qzd8a Qz13a3 Qz90 Qz1b10 Qzef9 Qz1b90 Qz5 Qz2cd Qz2db Qz162 Qz1b08.
Import Qz282f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

(* The surviving frame can be the old top, or the parent exposed by a pop. *)
Lemma ordered_survivor (s t:S) ev rec tail root stack hp:
spill_chain s ev rec ((ev,rec)::tail) ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->(packets_ordered s ((ev,rec)::tail) /\saved_marks s ((ev,rec)::tail)) ->packets_below s tail hp ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
ordered_head t.
Proof.
intros C N Full Old Below (Et & Ct & _) Obs Advance e top rest (E & R & Chain).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
split;[|exact(nested_mark_transport s t ev rec tail root stack N Obs (proj2 Old))].
refine(ordered_advance s t ev rec tail hp (proj1 Old) Below _ Advance).
intros p r I.
destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)).
Qed.

Lemma ordered_local (s t:S) ev rec tail root stack bs tx msg fence first hp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
ordered_head t.
Proof.
intros C N (_ & Full & _) Old Read Chain H.
exact(ordered_survivor s t ev rec tail root stack hp (proj2(proj2 C)) N Full (Old ev rec tail C)
(parked_below s ev rec tail bs tx msg fence first hp C Read Chain H)).
Qed.

Lemma ordered_pop (s t:S) child top ev rec tail root stack bs tx msg fence first hp:
current_chain s child top ((ev,rec)::tail) ->
nested_frames root stack ((child,top)::(ev,rec)::tail) ->
packet_state s child top ((ev,rec)::tail) ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((child,top)::(ev,rec)::tail) ->heap_ptr_at s hp ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
ordered_head t.
Proof.
intros C Nested (_ & Full & _) Old Read Chain H.
pose proof(parked_below s child top ((ev,rec)::tail) bs tx msg fence first hp C Read Chain H)as Bound.
destruct(Old child top ((ev,rec)::tail) C)as((PrevOrd & _) & Marks).
assert(Order:packets_ordered s ((ev,rec)::tail) /\saved_marks s ((ev,rec)::tail)).
{ split;[exact PrevOrd|intros p r I;exact(Marks p r (or_intror I))]. }
pose proof(proj2(proj2 C))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Prev:spill_chain s ev rec ((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub. }
refine(ordered_survivor s t ev rec tail root stack0 hp Prev N _ Order _).
- intros p r I;exact(Full p r (or_intror I)).
- intros p r I;exact(Bound p r (or_intror I)).
Qed.
End Qz2832.

Module Qz2833.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz22d8 Qz21b4 Qz21b3 Qz24d4 Qz1d6d Qz2831 Qz2832 Qz2830 Qz2063 Qz2093 Qz22d9 Qz22da Qz2430 Qz1bfe Qz1bf6 Qzdb Qz1403 Qz13d6 Qz1b19 Qz1bf Qz46 Qz250 Qz1c5 Qz1c2 Qz1b09 Qz2e3 Qzd8a Qz13c1 Qzd57 Qzf43 Qz17 Qz13a3 Qz90 Qz1b00 Qz2ff Qz1c3f Qz10 Qz1911 Qz1bec Qz1beb Qz1c30 Qz13e8 Qz1b90 Qz1b0a Qz5 Qz1fcd Qz190e Qzc.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import ListNotations.
Section Bank.
Local Abbreviation F:=HostMemory.HostMemory.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma ordered_bank_dispatch (s t:state 64 F)ev rec tail root stack l (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
extended_bank_byte(w2n op)=true ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
evaluate(frame_dispatch_call,s)=(None,t) ->Good s ->current_chain s ev rec tail ->
readable_launcher bs tx msg fence first s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
ordered_head s ->ordered_head t.
Proof.
intros Before After Check Fetch M N X Run Head Chain Read Res Old.
pose proof(proj1 X)as Exec.
pose proof(proj1(proj1 Exec))as Ev.
pose proof(proj2(proj1 Head) ev Ev)as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(logFields_refl s ev))Run)as(_ & _ & _ & Logs).
destruct(xinv_extended_bank_byteQ(relocated_segment s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(fun b len R=>R))Run)as(_ & Del).
destruct(extended_bank_byte_frame s t ev rec hp (w2n op) Check Fetch M Fr Low Gap H Max Exec Run)as(End & Obs).
refine(ordered_local s t ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X)) Old Read Res H (proj1 End) Obs _).
intros b len Item;left;destruct Item as[S|(header & cap & Slot & Data & Size & Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P & R & C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.

Lemma ordered_short_dispatch (en out:state 64 F)root stack ev rec tail l (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(early_dispatch_exit en op \/short_stack_at en op) ->
eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped en ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l en ->
evaluate(frame_dispatch_call,en)=(None,out) ->Good en ->current_chain en ev rec tail ->
readable_launcher bs tx msg fence first en ->reserved_chain en bs tx msg fence first ((ev,rec)::tail) ->
ordered_head en ->ordered_head out.
Proof.
intros Before After Short Fetch M N Live Call Head Chain Read Res Old.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof Ps as(Act & Tl & _).
pose proof(executing_stack_floor en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
pose proof(proj2(proj1 Head) ev Ev)as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Hp & Al & Hi & _) & _) & _).
change(w2n hp<=scratchStart)in Hi.
destruct(short_keeps_headers en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J & Cells).
assert(Foot:(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(early_exit_frame_catalog en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(short_stack_frame_catalog en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys & W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->gas_cell out ev i=gas_cell en ev i).
{ intros i I;destruct(operand_header ev rec i Fe Gap I);now apply Cells. }
assert(Bank:bank_words en out ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold active_child in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(short_operand_dispatch_bank en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo & Obs).
assert(Own:forall a,owned_packet_cell en ev a ->memory out a=memory en a).
{ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(anc_active_cell ev rec a Fe Low Gap X)as(_ & Hd & _).
destruct X as[(_ & Lt & _)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite frame_slot_offset in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
refine(ordered_local en out ev rec tail root stack bs tx msg fence first hp Chain N
Ps Old Read Res Hp (proj1 Wo) Obs _).
intros b len A;left;exact(active_packet_back en out ev rec Act Own b len A).
Qed.

Lemma ordered_pending (start head x y:state 64 F) j:
mapped head ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qzf43.driver_prefix head x ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
readable_launcher bs tx msg fence first x ->Good x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
ordered_head x ->~ordered_head y ->Qz24d4.log_pending (dec_clock x)y j.
Proof.
intros M Before After P Past Read Logs Run W Old Bad.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Past)as Sep.

destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & R) & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(buffer_prefix_reached head x P)).
destruct(frame_iteration_split _ _ _ (proj1 Mx)Run W)as[Finish|(pc & u & b & w & Pc & Fetch & Call & Grade & End & Cost)];[now left|].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hen.
pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Ren.
pose proof(ordered_frame x en eq_refl Old)as Oen.
pose proof(R ev rec tail(conj Ev(conj Cur Spill)))as Rt.
destruct(extended_bank_byte(w2n b))eqn:Check.
{ exfalso;apply Bad;apply(ordered_frame u y End).
exact(ordered_bank_dispatch
(frame_call_state(before_selection(dec_clock x))pc) u ev rec tail root stack l b Before After Check Fetch Mx Nest Xs Call Hen (conj Ev(conj Cur (spill_chain_memory (dec_clock x) en _ _ _ eq_refl Spill))) Ren (reserved_chain_mg (dec_clock x) en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt) Oen). }
destruct(classic(cleanup_step(dec_clock x)y j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|split]].
{ apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in *;lia|].
now rewrite N2Nat.id,Check. }
assert(No:~(early_dispatch_exit en b \/short_stack_at en b)).
{ intro Short;apply Bad;apply(ordered_frame u y End).
exact(ordered_short_dispatch en u root stack ev rec tail l b Before After Short Fetch Mx Nest Xs Call Hen (conj Ev(conj Cur (spill_chain_memory (dec_clock x) en _ _ _ eq_refl Spill))) Ren (reserved_chain_mg (dec_clock x) en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt) Oen). }
change(~early_dispatch_exit en b /\~short_stack_at en b);tauto.
Qed.
End Bank.
End Qz2833.

Module Qz2834.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz282d Qz21b3 Qz24d4 Qz2097 Qz2833 Qz2831 Qz2830 Qz2063 Qz2430 Qz1f55 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd57 Qzf43 Qzf Qz17 Qz2c4 Qz90 Qz10 Qz1911 Qz84d Qz5 Qz190e Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition switch_writer (codes:list N) (s t:S) j:Prop:=
cleanup_step s t j \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\
List.In(w2n b)codes).









End Boundary.
End Qz2834.

Module Qz2835.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d6c Qz2591 Qz274f Qz2592 Qz258b Qz2594 Qz2597 Qz258f Qz1a44 Qz21b4 Qz21b3 Qz2831 Qz2832 Qz2064 Qz2830 Qz2063 Qz2430 Qz24f0 Qz24ed Qz2312 Qz1f41 Qz21ae Qz1f42 Qz1f55 Qzd62 Qz3 Qz13d6 Qz436 Qz1bf Qz1c5 Qz1c2 Qzd8a Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz1c9a Qz17 Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->ordered_head s ->ordered_head t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved Old.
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
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s)
by exact(conj N(conj J(conj(conj St L)Ix))).
destruct(destruct_dispatch_meter input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as((Et & Ct & _) & _ & Obs).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(ordered_local s t ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old Saved C Hp Stt Obs _).
enough(H:destruct_headers s t bs tx msg fence first ev hp).
{ destruct H as(Del & Vector).
intros base len [D0|(q & c0 & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del base len D0);[left;now left|now right].
- destruct(Vector q base c0 S0 Data Size Small)as[(A & V & Z)|(Above & _)];[left;right;exists q,c0;auto 8|now right]. }
pose proof(proj1(proj2 X))as(Packet & _).
pose proof(proj2(proj2(proj2 X)))as Slot.
refine(header_post_result s ev l hp bs tx msg fence first t Slot _).
refine(header_dispatch s ev rec l hp bs tx msg fence first main sys t lower
Ms (proj1 Live) Site Fetch Fr Gap (executing_stack_floor s ev rec Live) Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
change(List.In f (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(destruct_prefix_headers input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(destruct_emit_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Good Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
- exact(destruct_deletion_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Good Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
Theorem ordered_after_destruct input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->readable_launcher bs tx msg fence first s ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_log_left s op) ->saved_pending s t j (fun _ op=>saved_destruct_left s op).
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;apply(ordered_frame u t End).
refine(ordered_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After
(orders_memory msg tx s en eq_refl Orders)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (readable_same bs tx msg fence first s en eq_refl Ready) (ordered_frame x en eq_refl Edge)).
Qed.
End Qz2835.

Module Qz2836.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1be6 Qz22dd Qz2247 Qz24d2 Qz2832 Qz2830 Qz2095 Qz2430 Qz1bea Qz1403 Qz1b19 Qz1bf Qz2e3 Qz1bd7 Qz13ff Qz17 Qz13a3 Qz90 Qz1b00 Qz1b10 Qz7e Qz1b90 Qz5 Qz1d Qz162.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordered_frozen (s t:S) ev rec tail root stack bs tx msg fence first hp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
bank_words s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
ordered_head t.
Proof.
intros C N Pack Old Read Res H (Exec & Obs) Cells.
refine(ordered_local s t ev rec tail root stack bs tx msg fence first hp C N
Pack Old Read Res H (proj1 Exec) Obs _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
intros b len A;left;exact(packet_headers_preserved s t ev rec Fr (proj1 Pack) Cells b len A).
Qed.

Lemma ordered_jump_load input ctxt s0 k (s t:S) ev rec tail root stack bs tx msg fence first hp l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) frame_dispatch_call s ->
(w2n op=53 \/w2n op=86 \/w2n op=87) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_head t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H _ _).
all:change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;
assert(Test:w2n op=53 \/exists c,w2n op=jump_byte c)by
(destruct Cases as[Num|[Num|Num]];[now left|right;exists false;exact Num|right;exists true;exact Num]);
destruct Test as[Code|(c & Code)];rewrite Code in Fetch.
- exact(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call).
- exact(jump_frame_banks c s t ev rec Fetch M Fr Gap (proj1 X) Call).
- intros a A _;exact(calldata_owned input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call a A).
- intros a A _;exact(jump_owned c s t root stack ev rec tail l Fetch M N X Call a A).
Qed.

Lemma ordered_arithmetic input ctxt s0 k (s t:S) ev rec tail root stack bs tx msg fence first hp l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) frame_dispatch_call s ->
read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_head t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H _ _).
- exact(arithmetic_frame_banks input ctxt s0 k s t ev rec _ D Site (proj2(log_arith_checks op Cases)) Fetch M Fr Gap (proj1 X) Call).
- intros a A _;destruct(log_arith_checks op Cases)as(Check & Price).
exact(arith_owned input ctxt s0 k s t root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch M N X Res Call a A).
Qed.
End Qz2836.

Module Qz2837.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz22e6 Qz2390 Qz20c8 Qz22c9 Qz24dc Qz2097 Qz2836 Qz2831 Qz2064 Qz2830 Qz2063 Qz223c Qz2430 Qz24e4 Qz2312 Qz1f55 Qzd62 Qz1bf6 Qz3 Qz436 Qz1bf Qz46 Qz1c5 Qz1c2 Qz1b09 Qzd8a Qz1ba9 Qzd57 Qz1ad0 Qz1c9a Qz90 Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
((op=49 \/op=63 \/op=59) \/ (op=60 /\copy_ready s)) ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
readable_launcher bs tx msg fence first s ->ordered_head s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
ordered_head t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Read Old Fetch Call.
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
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp
(conj Ev(conj Cur Spill)) N (proj1(proj2 X)) Old Read C Hp _ _).
- destruct Kind as[Kind|(-> & Copy)].
+ destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _).
exact(conj (proj1 Xt) Obs).
+ destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _).
exact(conj (proj1 Xt) Obs).
- intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
destruct Kind as[Kind|(-> & Copy)].
{ exact(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Copy Buf Root Site U P Time Floor Order N Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Fetch Call Before KeyGap After
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell)).
Qed.

Theorem ordered_after_accounts input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->
metered_head x ->ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ b=>log_writer_filter s b) ->saved_pending s t j (fun _ b=>saved_extcopy_left s b).
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Read Fuel Old Bad Pending.
destruct Pending as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj (conj Other _) _)))))).
all: intro Kind;apply Bad;apply(ordered_frame u t End);
refine(ordered_account_dispatch input ctxt s0 k sys en u (w2n op) lower bs pl rows n bo arr tx log buf address msg fence first lo
D _ Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After Key
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start x en eq_refl (N.le_sub_l _ _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
(readable_same _ _ _ _ _ x en eq_refl Read) (ordered_frame x en eq_refl Old) Fetch Call).
- now left.
- right;exact(conj Kind(proj1(meter_ranges x en Fuel eq_refl))).
Qed.
End Qz2837.

Module Qz2838.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21c2 Qz21e4 Qz21c5 Qz2316 Qz2836 Qz2831 Qz2064 Qz2830 Qz2063 Qz223c Qz2430 Qz2456 Qz24e8 Qz247e Qz2312 Qz24e6 Qz22ed Qz2482 Qz1f41 Qz21ae Qz1f55 Qzd62 Qz1bf6 Qz3 Qz2da Qz1403 Qz436 Qz1bf Qz46 Qz1c5 Qz1c2 Qz1b09 Qzd8a Qz1ba9 Qzd57 Qz1ad0 Qz1bed Qz1c9a Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1175.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma ordered_exclude (x t:S) j (R:S->word 8->Prop)(test:N->Prop):
let s:=dec_clock x in
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>R s op) ->
(forall en u op,state_frame en=state_frame s ->clock en<=clock s ->reached frame_iteration s frame_dispatch_call en ->
R s op ->test(w2n op) ->eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->ordered_head en ->ordered_head u) ->
saved_pending s t j (fun en op=>R s op /\~test(w2n op)).
Proof.
intros s Old Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)] Step;[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(ordered_frame u t End).
exact(Step en u op eq_refl (N.le_refl _) Site Other Test Fetch Call (ordered_frame x en eq_refl Old)).
Qed.

Theorem ordered_self input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record s tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->ordered_head s ->ordered_head t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _) Fetch Call Saved Old.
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
destruct(W _ (or_intror Clear0) Hand0 Cell0)as(_ & Bank & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old Saved C Hp Bank _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(proj2(W x (or_intror(conj Cls(conj Unt(conj Rx Skip)))) Hand Cell)))).
Qed.

Theorem ordered_after_self input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record x tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_tstore_left s op) ->saved_pending s t j (fun _ op=>saved_self_left s op).
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(ordered_exclude x t j saved_tstore_left (fun v=>v=71) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(ordered_self input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor _ Before After
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Old).
change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
Qed.
End Qz2838.

Module Qz2839.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20b0 Qz21b4 Qz2380 Qz2381 Qz21b3 Qz2097 Qz2838 Qz2832 Qz2064 Qz2830 Qz2063 Qz2430 Qz24ed Qz2312 Qz24ec Qz1f55 Qzfad Qzd91 Qz1c5 Qzd8a Qz113c Qzd57 Qz17 Qz13a3 Qz90 Qz2ff Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_after_log (start x t:S) bs pl rows n bo arr tx log buf address msg fence first lo j:
let s:=dec_clock x in
mapped start ->reached Qz1d.entry_call start frame_iteration s ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_launcher bs tx msg fence first x ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_sstore_left s op) ->saved_pending s t j (fun _ op=>saved_log_left s op).
Proof.
intros s M At Ax Good Read Before After Sep Bank Fuel Edge Bad Pending.
refine(ordered_exclude x t j saved_sstore_left (fun v=>160<=v<=164) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
assert(Arena:guest_arenas en)by(change(guest_arenas(state_frame en));rewrite Eq;exact Ax).
pose proof(proj1(meter_ranges x en Fuel Eq))as Copy.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(selected_buffer start x en Eq Le Bank)as Bn.
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)
as(((B & Xs) & Res) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bn as(e & rr & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(copy_cells en ev Buf Arena (Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word en ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned en ev)as Al.
destruct(log_meter_dispatch start en u root stack ev rec tail l (w2n op) _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St & Obs) & _).
destruct Rt as(hp & _ & _ & _ & H & _ & Max & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
pose proof(Res ev rec tail Chain)as C.
pose proof(active_log_range start en u root stack ev rec tail l (w2n op) _ _ bs tx msg fence first hp C H Max
(proj1(proj1 Head) ev Ev) M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as Origin.
exact(ordered_local en u ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X)) Old (readable_same _ _ _ _ _ x en Eq Read) C H (proj1 St) Obs
(log_packet_origin en u ev rec l hp (proj2(proj2(proj2 X))) Origin)).
Qed.
End Qz2839.

Module Qz283a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bae Qz1be6 Qz24d9 Qz22e0 Qz24db Qz2836 Qz2830 Qz2430 Qz1403 Qz1b19 Qz1bf Qz2e3 Qz17 Qz13a3 Qz90 Qz7e Qz1b90 Qz5 Qz1d Qz162 Qz1c56.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordered_lookup input ctxt s0 k (s t:S) ev rec tail root stack bs tx msg fence first hp l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) frame_dispatch_call s ->
(w2n op=64 \/w2n op=92) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_head t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H _ _).
all:unfold w2w in Fetch;destruct Cases as[Eq|Eq];rewrite Eq in Fetch.
- exact(arithmetic_frame_banks input ctxt s0 k s t ev rec (n2w 64) D Site ltac:(vm_compute;reflexivity) Fetch M Fr Gap (proj1 X) Call).
- exact(tload_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call).
- intros a A _.
exact(anc_log_owned input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity) Fetch M N X Res Call a A).
- intros a A _.
exact(tload_log_owned input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N X Res Call a A).
Qed.

Lemma ordered_memory (s t:S) ev rec tail root stack bs tx msg fence first hp l op:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
w2n hp<=scratchStart ->bank_words s t ev rec ->memory_actions s t ev rec op ->ordered_head t.
Proof.
intros C N X Old Read Res H Max Bank (_ & _ & _ & Low & Cells).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H Bank _).
intros a A _;exact(packet_cells_preserved s t root stack ev rec tail l hp N X H Cells
(fun x _ B=>Low x ltac:(lia)) a A).
Qed.
End Qz283a.

Module Qz283b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz24d7 Qz24da Qz24db Qz21b3 Qz24d4 Qz2836 Qz2831 Qz283a Qz2830 Qz2063 Qz2430 Qz2312 Qz1f55 Qz13d6 Qz1b19 Qz1c5 Qz1c2 Qz2e3 Qzd8a Qz17 Qz1bfd Qz13a3 Qz90 Qz1c0b Qz1bbf Qz1c3f Qz10 Qz1c30 Qz1be8 Qz7e Qz5 Qz1d Qzc Qz5f.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem ordered_basic input ctxt s0 k (x y:S) j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped x ->reached Qz1d.entry_call start frame_iteration (dec_clock x) ->
guest_arenas x ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
ordered_head x ->~ordered_head y ->Qz24d4.log_pending (dec_clock x)y j ->
saved_pending (dec_clock x)y j (fun _ b=>after_memory_filter (dec_clock x)b).
Proof.
intros D start M Iter Arena Sep Bank Read Logs Step W Old Bad [Clean|(NC & pc & b & Pc & Fetch & Other)].
{ now left. }
pose proof(reached_iteration_dispatch _ _ (dec_clock x) y j pc(proj1 M)Iter Step W NC Pc)as Site.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)as Tick.
destruct Tick as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(frame_iteration_split(dec_clock x)y j(proj1 M)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
right;exists pc,b,u;refine(conj Pc(conj Fetch(conj _ (conj Call(conj End _))))).
{ exact(reached_iteration_dispatch _ _ (dec_clock x) y j pc(proj1 M)(reached_root _ _) Step W NC Pc). }
assert(Fail:~ordered_head u)by(intro Yes;exact(Bad(ordered_frame u y End Yes))).
pose proof(xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xe.
pose proof(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))as Res.
pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Re.
pose proof(ordered_frame x en eq_refl Old)as Oe.
assert(C:current_chain en ev rec tail)by exact(conj Ev(conj Cur(spill_chain_memory(dec_clock x) en _ _ _ eq_refl Spill))).
pose proof(proj2(proj1 Logs) ev Ev)as(_ & (_ & _ & _ & _ & _ & _ & (hp & old & fresh & warm & Hp & _ & Max & _) & _) & _).
assert(LoadOk:after_load_filter (dec_clock x)b).
{ destruct Other as(I & E & Sht);refine(conj I(conj E(conj Sht _))).
assert(No:~(w2n b=53 \/w2n b=86 \/w2n b=87)).
{ intro Cases;apply Fail;exact(ordered_jump_load input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call). }
clear - No;tauto. }
assert(Ar:after_arith_filter (dec_clock x)b).
{ split;[exact LoadOk|intro Cases;apply Fail;exact(ordered_arithmetic input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
assert(Look:after_lookup_filter (dec_clock x)b).
{ split;[exact Ar|intro Cases;apply Fail;exact(ordered_lookup input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
apply NNPP;intro Miss;apply Fail.
destruct Bank as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;change(active_child x ev)in Ev;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
pose proof(executing_stack_floor en ev rec(proj1 Xe))as Low.
refine(ordered_memory en u ev rec tail root stack bs tx msg fence first hp l (w2w b) C Nest Xe Oe Re Res Hp Max _
(basic_memory_actions input ctxt s0 k D x pc u ev rec b Site Fetch M Fr Low Gap (proj1 Xe) Buf Arena Call Look Miss)).
assert(Kind:w2n b=81 \/exists rev,w2n b=output_byte rev)by(apply NNPP;intro No;exact(Miss(conj Look No))).
unfold w2w in Fetch;destruct Kind as[Hit|(rev & Hit)];rewrite Hit in Fetch.
- exact(mload_dispatch_bank en u ev rec Fetch M Fr Gap (proj1 Xe) Buf Arena Call).
- exact(output_dispatch_bank input ctxt s0 k en u rev ev rec D Site Fetch M Fr Gap (proj1 Xe) Buf Arena Call).
Qed.
End Qz283b.

Module Qz283c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz22e0 Qz24dc Qz22e1 Qz21b3 Qz24d4 Qz20c9 Qz2097 Qz283b Qz2836 Qz2831 Qz2830 Qz2063 Qz2430 Qz2470 Qz2312 Qz1f55 Qz437 Qz13d6 Qz1b19 Qz436 Qz1bf Qz1c5 Qz1c2 Qz1b09 Qz2e3 Qzd8a Qz22 Qz2069 Qz17 Qz13a3 Qz90 Qz1c3f Qz10 Qz1c30 Qz7e Qz1b0a Qz1a3 Qz5 Qz67b Qz1d Qzc Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_range input ctxt s0 k (x t:S) j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
metered_head x ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->mapped x ->reached Qz1d.entry_call start frame_iteration (dec_clock x) ->
guest_arenas x ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,dec_clock x)=(None,t) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
ordered_head x ->~ordered_head t ->Qz24d4.log_pending (dec_clock x)t j ->
saved_pending (dec_clock x)t j (fun _ b=>log_writer_filter (dec_clock x)b).
Proof.
intros D start Meter Sponge PL Mx At Arena Sep Bank Read Logs Step W Old Lost Pending.
pose proof(ordered_basic input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo D Mx At Arena Sep Bank Read Logs Step W Old Lost Pending)as Mid.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Pre & _).
destruct Mid as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(read_memory_code en (w2n op)))as[Test|No].
2:{ destruct(memory_partition en (w2n op) No (log_read_case _ _ Other))as[In|(_ & Fail)];[exact In|].
exfalso;exact(proj2(proj2(meter_ranges x en Meter eq_refl)) _ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(xinv_data x en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xen.
pose proof(reserved_chain_mg x en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))as Cen.
pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Re.
pose proof(ordered_frame x en eq_refl Old)as Oe.
assert(C:current_chain en ev rec tail)by exact(conj Ev(conj Cur(spill_chain_memory x en _ _ _ eq_refl Spill))).
destruct Bank as(e & r0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_ & (hp & old & fresh & warm & Ptr & _ & Max & BT & TF & FM & _) & _).
pose proof(keccak_ready_at_dispatch start en M (declaration_base guestAst _ s0 D) Hit)as KR.
destruct(memory_read_interval input ctxt s0 k en u (w2n op) ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap Ptr Max Call)
as(_ & Keys & Keep).
destruct(saved_range_cells input ctxt s0 k en u (w2n op) ev rec D Hit Test (proj2 Other) KR Mx Arena Live Buf Fetch Fr Low Gap Call)
as(Bank & _).
destruct(log_range_cells input ctxt s0 k en u (w2n op) ev rec D Hit Test (proj2 Other) KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(_ & Cells).
apply Lost;apply(ordered_frame u t End).
refine(ordered_frozen en u ev rec tail root stack bs tx msg fence first hp C Nest (proj1(proj2 Xen)) Oe Re Cen Ptr Bank _).
pose proof(proj1(proj1(proj2 Xen)))as Full.
intros z Z _;refine(packet_cells_preserved en u root stack ev rec tail l hp Nest Xen Ptr Cells _ z Z).
intros a A Fit.
destruct(packet_heap_reserved en ev rec hp a (full_pair en ev rec Full) Fr Ptr A Fit)as(base & len & R & Cw).
destruct Cen as(owns & _ & Res).
pose proof(proj2(Res ev rec (or_introl eq_refl) base len R)).
unfold contained_word in Cw;apply Keep;lia.
Qed.
End Qz283c.

Module Qz283d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz2097 Qz1d7c Qz2836 Qz2838 Qz2064 Qz2830 Qz2063 Qz223c Qz2430 Qz24e8 Qz2312 Qz24ea Qz20cd Qz22bd Qz22be Qz1f41 Qz21ae Qz1f55 Qzd62 Qz3 Qz160b Qzd91 Qz1c5 Qzd8a Qzd57 Qz1ad0 Qz17 Qz60f Qz7e Qz1a3 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem ordered_after_sload input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_self_left s op) ->saved_pending s t j (fun _ op=>saved_sload_left s op).
Proof.
intros s D start builder main M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad Pending.
refine(ordered_exclude x t j saved_self_left (fun v=>v=84) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)as(((H & Xs) & Chain) & _).
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as(_ & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof(proj1(meter_ranges x en Fuel Eq))as Copy.
pose proof(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)as Len.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Here.
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack en ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word en ev 32)A). }
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
rewrite <-(f_equal globals Eq:globals en=globals s)in Key.
pose proof(layout_head_cache start en bs pl rows n bo arr tx log buf address msg fence first lo kb Key Len)as CacheHead.
refine(ordered_frozen en u ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old (readable_same _ _ _ _ _ x en Eq Ready) (Chain ev rec tail(conj Ev(conj Cur Spill))) Hp
(proj1(initialized_sload_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call)) _).
intros z Own High.
destruct(packet_scratch_shape en root stack ev rec tail l hp N X Hp Hi z Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(initialized_sload_cell input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower z
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch).
Qed.
End Qz283d.

Module Qz283e.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz440 Qz2f5 Qz1 Qz2f4 Qz352 Qz1bf Qz444 Qz942 Qz6d1 Qz13b4 Qz10 Qz5 Qzee9 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma store_cursor {F}(s t:state 64 F):
code s=guest_table ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
ordered_record_globals(globals s) ->ordered_record_globals(globals t).
Proof.
intros C Fetch Run Order.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
set(en:=dispatch_entry s(n2w 85)).
assert(Op:has_word en(strlit "op")(w2w(n2w 85:word 8):word 64)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(fun z r=>ordinary_dispatch_cursor en z (n2w 85) r C Op eq_refl Order)as Cursor.
destruct(frame_call_execution s t _ k C Fetch Run W)as(z & j & J & [(rv & Body & -> & _)|(exn & h & Body & Error & _)]).
- exact(Cursor z _ Body I).
- destruct(Cursor z _ Body I)as(rec & Cur & Ord).
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
assert(Cz:code caught=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
assert(Checks:excludes_site sp_unsafe neutral frame_error_call=true /\check_live false frame_error_call=true /\directly_safe frame_error_call)
by(vm_compute;repeat split;reflexivity).
destruct Checks as(Ex & Live & Safe).
exists rec;split.
+ rewrite(run_keeps_key _ _ (proj2 active_writer_table)(frame_error_call,caught) Cz eq_refl _ _ Error);exact Cur.
+ exact(cap_run frame_error_call caught t(w2n rec) None Cz Ex Live Safe Ord Error I).
Qed.
End Qz283e.

Module Qz283f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz228a Qz283e Qzdb Qz2da Qz13d2 Qz1bf Qz46 Qz1ffe Qze5 Qzd8a Qz113c Qz1bed Qz90 Qz6d1 Qzef9 Qz843 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Definition store_observer {F}(s t:state 64 F) ev rec:=
forall a,sstore_word ev a ->scratchStart<=w2n a ->w2n rec<=w2n a ->
handler_outside ev rec a ->memory t a=memory s a.

Theorem store_placement {F}(s t:state 64 F) ev rec l:
code s=guest_table ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->placed_frame_buffer s ev ->
startup_stack t ev rec ->store_observer s t ev rec ->
(forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->fp_floor(w2n fp)(globals t)) ->
observed_equal s t ev rec /\placeP t ev rec l /\placed_frame_buffer t ev.
Proof.
intros C Fetch Run Fr Gap ((St & Bank & Record) & Pl & Log) Buf Stack Watch Mono.
pose proof St as(E & R & _ & b & sp & cap & fp & top & B & _ & K & _ & _ & _ & _ & T & Fp & _ & Ord & _).
destruct Bank as(base & size & ptr & B0 & K0 & T0 & Top & Apart).
rewrite T in T0;injection T0 as <-;rewrite B in B0;injection B0 as <-;rewrite K in K0;injection K0 as <-.
assert(Order:ordered_record_globals(globals s))by(exists rec;split;[exact R|exists fp,top;auto]).
destruct(store_cursor s t C Fetch Run Order)as(r & Cr & f & p & Fp' & Ptr & _ & Limit).
pose proof Stack as(Et & Rt & _);rewrite Rt in Cr;injection Cr as <-.
destruct Record as(e & r & A & Cur & _ & Low & _ & Saved).
unfold active_child in E,A;rewrite E in A;injection A as <-;rewrite R in Cur;injection Cur as <-.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:observed_equal s t ev rec).
{ intros a (H & D).
assert(Band:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct H as[(i & I & ->)|Large];[rewrite frame_slot_offset by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;
rewrite frame_slot_offset in Band by lia;lia. }
assert(Keep:forall i,List.In i [8;24;32;40;88;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;cbn[List.In]in I;unfold gas_cell.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply frame_slot_offset;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]];
intros j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !frame_slot_offset in Eq by lia;lia. }
split;[exact Obs|split].
- split.
+ split;[exact Stack|split].
* exists b,cap,p;rewrite !Keep by(cbn;auto 8);auto 8.
* exists ev,rec;split;[exact Et|split;[exact Rt|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Link:forall i,i<64 ->i<>32 ->memory t(rec+n2w i)%w=memory s(rec+n2w i)%w).
{ intros i I Ne;apply Obs;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]. }
unfold gas_cell,load_table in *;rewrite !Link by lia;exact Saved.
+ split;[intros u v D H;rewrite Keep in D,H by(cbn;auto 8);exact(Pl u v D H)|rewrite Keep by(cbn;auto 8);exact Log].
- destruct Buf as(w & Fw & Rest);destruct(Mono w Fw)as(w' & Fw' & Le).
exists w';split;[exact Fw'|].
unfold gas_cell in Keep;unfold load_table in *;rewrite !Keep by(cbn;auto 8);lia.
Qed.
End Qz283f.

Module Qz2840.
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
Import Qz283f Qz1bf6 Qz46 Qze5 Qz90 Qz1b00 Qz1b03 Qz5 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.

Import ListNotations.

Lemma store_scratch {F}(s t:state 64 F) ev rec hp:
pair_packet s ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->heap_ptr_at s hp ->w2n hp<=scratchStart ->
store_observer s t ev rec ->
forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x.
Proof.
intros Pack Fr Gap Hp Hi Watch x Cell High.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;lia).
assert(Band:w2n rec+104<=w2n x /\(w2n x<w2n ev \/w2n x=w2n ev+88 \/w2n x=w2n ev+136)).
{ destruct(active_cell_shape_hp s ev rec hp x Pack Fr Hp Cell)as[H|[H|[->| ->]]];rewrite ?Off by lia;lia. }
apply Watch;[|exact High|lia|split;[|intro Eq;rewrite Eq,R32 in Band;lia]];
intros i I Eq;cbn[List.In]in I;rewrite Eq,Off in Band by lia;lia.
Qed.
End Qz2840.

Module Qz2841.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz254b Qz24ac Qz255f Qz22b9 Qz1d7c Qz1a55 Qz248f Qz2430 Qz228a Qz1f41 Qz283f Qz2840 Qz1f42 Qzd62 Qz3 Qz160b Qz13d2 Qz1b19 Qz436 Qz191e Qzd91 Qz1bf Qz46 Qz1ffe Qz1b09 Qzd8a Qz113c Qzd57 Qz1ad0 Qz1bed Qz17 Qz13a3 Qz1b00 Qz60f Qzef9 Qz19d Qz31f Qz7e Qz9ff Qz115a Qz1b90 Qz1a3 Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem store_dispatch_placement input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
placed_frame_buffer s ev ->
observed_equal s t ev rec /\placeP t ev rec l /\placed_frame_buffer t ev /\
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->sstore_word ev (ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t /\startup_stack t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
- destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt & Stack).

assert(Watch:store_observer s t ev rec).
{ intros watch High Top Level Hand.
destruct Position as[Pos|Pos].
- exact(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
- exact(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
}
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
assert(Mono:forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->fp_floor(w2n fp)(globals t)).
{ intros fp Fp.
pose proof(reached_return_time _ _ _ _ Site)as Tick;rewrite Call in Tick;cbn[snd]in Tick.
refine(dispatch_fp_mono s t (w2n fp)lower None Code _ Call Logic.I ltac:(lia) _).
- intros p x args Sub Here LowX.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start x p lower M Base U P Al(Qz1a3.reached_trans _ _ _ _ _ _ At Sub)LowX).
- exists fp;auto using N.le_refl. }
destruct(store_placement s t ev rec l Code Fetch Call Fr Gap (conj(proj1 X)(proj2(proj2 X))) Buf Stack Watch Mono)as(Obs & Place & Buffer).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
split;[exact Obs|split;[exact Place|split;[exact Buffer|]]].
exact(store_scratch s t ev rec hp (full_pair s ev rec (proj1(proj1(proj2 X)))) Fr Gap Hp Limit Watch).
Qed.
End Qz2841.

Module Qz2842.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2247 Qz2097 Qz2838 Qz2832 Qz2064 Qz2830 Qz2063 Qz1a55 Qz2430 Qz1a6b Qz2312 Qz24ea Qz24ec Qz1f41 Qz21ae Qz2841 Qz1f55 Qzd62 Qz3 Qz160b Qz436 Qz191e Qz1c5 Qzd8a Qzd57 Qz1ad0 Qz17 Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem ordered_after_sstore input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_sload_left s op) ->saved_pending s t j (fun _ op=>saved_sstore_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Pending.
refine(ordered_exclude x t j saved_sload_left (fun v=>v=85) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)as(((H & Xs) & C) & _).
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l & X) & _).
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as J.
pose proof(readable_same bs tx msg fence first x en Eq Ready)as Target.
pose proof J as(Ix & (child & rr & a & b & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf).
pose proof St as(E' & _);pose proof(proj1 Se)as Ee.
unfold active_child in Ev,E',Ee;rewrite Ev in E',Ee;injection E' as <-;injection Ee as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _).
rewrite <-(f_equal globals Eq:globals en=globals s)in Key.
destruct(store_dispatch_placement input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys (reached_trans _ _ _ _ _ _ At Site) Time N X (C ev rec tail Chain)
(proj1(meter_ranges x en Fuel Eq)) J SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before) Key
(proj1(proj2 Target)) (proj2(proj2(proj1 Ix))) Older Above Stop Target
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout) Buf)
as(Obs & Place & Buffer & Hot).
refine(ordered_local en u ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X)) Old Target (C ev rec tail Chain) Hp (proj1(proj1 Place)) Obs _).
intros base len A;left;exact(packet_headers_preserved en u ev rec Fr (proj1(proj1(proj2 X))) Hot base len A).
Qed.
End Qz2842.

Module Qz2843.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21c2 Qz2097 Qz1d7c Qz2836 Qz2838 Qz2064 Qz2830 Qz2063 Qz223c Qz2430 Qz2456 Qz24e4 Qz2395 Qz2312 Qz24e6 Qz247c Qz1f41 Qz21ae Qz25c2 Qz1f55 Qzd62 Qz1bf6 Qzdb Qz3 Qz437 Qz160b Qz1403 Qzd91 Qz1bf Qz46 Qz1c5 Qz1b09 Qzd8a Qz22 Qzd57 Qz1ad0 Qz17 Qz90 Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->ordered_head s ->ordered_head t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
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
intros Read Old.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old Read (Chain ev rec tail(conj Ev(conj Cur Spill))) Hp (proj1(Watch 72(or_introl eq_refl))) _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Root Site Cut U P After Fr Gap Lo (proj1(proj1 X)) Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell))).
Qed.

Theorem ordered_after_tstore input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->readable_launcher bs tx msg fence first x ->ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_extcopy_left s op) ->saved_pending s t j (fun _ op=>saved_tstore_left s op).
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Read Edge Bad Pending.
refine(ordered_exclude x t j saved_extcopy_left (fun v=>v=93) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(ordered_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After _ _ Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same _ _ _ _ _ x en Eq Read) Old).
- change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qz2843.

Module Qz2844.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21b3 Qz24d4 Qz2097 Qz2837 Qz2839 Qz283c Qz2838 Qz283d Qz2842 Qz2843 Qz2830 Qz2063 Qz1a55 Qz2430 Qz24ed Qz2312 Qz1f41 Qz1f55 Qzd62 Qz3 Qz160b Qz436 Qz191e Qz1c5 Qzd57 Qz1ad0 Qz17 Qz2ff Qz60f Qz10 Qz7e Qz1a3 Qz5 Qz1d Qzc Qz9ec Qz1830 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem ordered_writers input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
Qz24d4.log_pending s t j ->saved_pending s t j (fun _ op=>saved_log_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof(proj2(proj1(proj2 Before)))as Fields.
refine(ordered_after_log start x t bs pl rows n bo arr tx log buf address msg fence first lo j
M Hit Arena Good Ready B After Sep Bank Fuel Edge Bad _).
refine(ordered_after_sstore input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad _).
refine(ordered_after_sload input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad _).
refine(ordered_after_self input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia) Fields B After Layout Sep Bank Joint Ready Edge Bad _).
refine(ordered_after_tstore input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time B After Fields Key Early PL Layout Sep Bank Joint Fuel Ready Edge Bad _).
refine(ordered_after_accounts input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys At U P Time ltac:(lia) B After KeyGap Sep Bank Joint Ready Fuel Edge Bad _).
exact(ordered_range input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo
D Fuel SP PL Mx Hit Arena Sep Bank Ready Good Run W Edge Bad Pending).
Qed.
End Qz2844.

Module Qz2845.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2819 Qz21b4 Qz21b3 Qz24d4 Qz2097 Qz2834 Qz2835 Qz2844 Qz2064 Qz2830 Qz2063 Qz2094 Qz1a55 Qz2430 Qz1f41 Qz21ae Qz1f55 Qzd62 Qz3 Qz160b Qz436 Qz191e Qz1c5 Qzd57 Qz1ad0 Qz17 Qz60f Qz10 Qz7e Qz5 Qz1d Qzc Qz9ec Qz1830 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem order_routes input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
joint_live bs pl rows n bo arr tx log builder msg fence first (dec_clock t) ->
Qz24d4.log_pending s t j ->switch_writer after_destruct_reads s t j.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Post Pending.
pose proof(ordered_writers input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending)as Mid.
destruct(ordered_after_destruct input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia)
(readable_same bs tx msg fence first x s eq_refl Ready)
(proj1(proj2 Before))
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x s eq_refl Good)
B After (storage_layout_frame _ x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After eq_refl Layout) Post
(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)
(selected_buffer _ x s eq_refl ltac:(change(clock x-1<=clock x);lia) Bank) Joint Edge Bad Mid)
as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|].
destruct Pending as[Finish|(NC & _)];[now left|right;split;[exact NC|]].
destruct Other as((((((((Filter & Accounts) & Ext) & Store) & Self) & LoadNo) & Sstore) & Logs) & Kill).
destruct Filter as(AfterMem & Bytes).
destruct AfterMem as((((Bytes0 & NotEarly & Short & _) & _) & _) & _).
exists pc,op;refine(conj Pc(conj Fetch(conj NotEarly(conj Short _)))).
clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold packet_writers in Bytes;cbn[List.In]in Bytes.
unfold after_destruct_reads;cbn[List.In];lia.
Qed.
End Qz2845.

Module Qz2846.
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
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Lemma clock_identifies_prefix {F}(head a b:state 64 F):
Qzf43.driver_prefix head a ->Qzf43.driver_prefix head b ->
clock a=clock b ->a=b.
Proof.
intros A B Eq.
set(C:=fun z:state 64 F=>clock z=clock a ->a=z).
assert(Trace:forall t,Qzf43.driver_prefix head t ->clock a<=clock t ->layout_trace head C t).
{ intros t P;induction P as[|x y Pr IH On Step];intro Le;[constructor|].
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T.
exact(layout_next head C x y (IH ltac:(lia)) Pr On ltac:(unfold C;lia) Step). }
exact(trace_through head C a b (Trace a A (N.le_refl _)) B (fun _=>eq_refl) ltac:(lia) (eq_sym Eq)).
Qed.

Lemma finish_work {F}(s t mid:state 64 F) k:
code s=guest_table -> evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
evaluate(frame_step_select,before_selection s)=(None,mid) ->has_word mid(strlit "done")(n2w 1) ->
cleanup_step s t k.
Proof.
intros C E W Sel Done.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid0 & j & h & Select & J & Finish & H & ->).
change(evaluate(frame_step_select,before_selection s)=(None,mid0))in Select.
rewrite Select in Sel;injection Sel as ->.
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change (k=2+(1+j+h)) in K;lia.
- destruct (frame_fetch_byte _ _ Call) as (byte & Byte).
assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context [match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold has_word in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.

Theorem exact_cleanup_switch {F}(head mid b:state 64 F):
mapped head ->reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->read_origin head mid b ->
exists x z j,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,z) /\enters_loop frame_guard z=true /\
clock z=clock b /\state_frame b=state_frame z /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\cleanup_step (dec_clock x)z j.
Proof.
intros M Hit Done Run (pre & next & Pr & Enter & Iter & Next & _ & _ & Tick & _).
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
assert(Ident:z=next)by exact(clock_identifies_prefix head z next (prefix_next head x z Past On Step)
(prefix_next head pre next Pr Enter Iter) Tick).
exists x,z,j;refine(conj Past(conj On(conj Step(conj _ (conj eq_refl(conj eq_refl(conj W _))))))).
- now rewrite Ident.
- exact(finish_work (dec_clock x) z mid j (proj1(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))) Step W Sel Done).
Qed.
End Qz2846.

Module Qz2847.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz26b2 Qz26b1 Qz2834 Qz2068 Qz3 Qz1 Qz159 Qz13c0 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz4be Qzf43 Qzf Qz2a3 Qz2c4 Qz10 Qz1911 Qz19d Qz7e Qz50 Qz10f1 Qz5f2 Qz1a3 Qz5 Qz1d Qzc Qz1d5b Qz1221.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Lemma dispatch_route_exact {F}(u x:state 64 F):
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
exists pc,eval u (gas_load(strlit "ev")0)=Some pc /\x=frame_call_state(before_selection u)pc.
Proof.
intros R.
destruct R as(q & a & Q & A & R);injection Q as <-.
destruct R as(q & b & Q & B & R);injection Q as <-.
assert(a=before_selection u).
{ exact(resume_before _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct R as(q & c & Q & C & R);injection Q as <-.
destruct R as(q & d & Q & D & R);injection Q as <-.
destruct R as(q & e & Q & E & R);injection Q as <-.
destruct R as(q & f & Q & F0 & R);injection Q as <-.
destruct R as(q & g & Q & G & _ & ->);injection Q as <-.
inversion C;subst;inversion D;subst;inversion E;subst;inversion F0;subst;inversion G;subst.
match goal with H:eval _ (Const _) = Some _ |- _ =>injection H as <- end.
eexists;split;[|reflexivity];assumption.
Qed.

Lemma dispatch_not_cleanup {F}(u x y z:state 64 F) j:
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
code x=guest_table ->evaluate(frame_dispatch_call,x)=(None,y) ->~cleanup_step u z j.
Proof.
intros Path Code Call (mid & t & r & Step & Done & _).
destruct(resume_selection u x y Path Code Call)as(v & Sel & Frame & T & Keys).
rewrite Step in Sel;injection Sel as <-.
unfold has_word in Done;rewrite(Keys _ (or_introl eq_refl))in Done.
pose proof(bind_same u (strlit "done")(n2w 0))as Off.
unfold has_word in Off;unfold before_selection in Done;rewrite Off in Done;discriminate Done.
Qed.

Import SourceSemantics.

(* The local pc and err bindings matter for dispatch. Reconstruct the
   actual step rather than identifying states from their memories. *)
Theorem exact_dispatch_switch (start sys head a b:state 64 HostMemory.HostMemory) (op:word 8) codes:
code start=guest_table ->reached Qz1d.entry_call start system_body sys ->
reached system_body sys driver head ->reached driver head frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->read_origin head a b ->
List.In(w2n op)codes ->~priced_stack_at a op ->
exists x y j,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
clock y=clock b /\state_frame b=state_frame y /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\
switch_writer codes (dec_clock x)y j.
Proof.
intros C Base Hd At Fetch Run (pre & next & _ & _ & _ & Next & _ & _ & Tick & _) I Price.
destruct(recover_relative_route _ _ _ _ system_body start sys a dispatch_iteration_route
ltac:(vm_compute;reflexivity) C Base (reached_trans _ _ _ _ _ _ Hd At))as(iter & Seen & R).
destruct(system_iteration_prefix start sys iter C Base Seen)as(h & x & Visit & Past & On & Eq).
assert(h=head)by(exact(unique_system_driver sys h head (path_code _ _ C _ _ Base) Visit Hd)).
subst h iter.
pose proof(path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Base (reached_trans _ _ _ _ _ _ Hd At)))as Code.
destruct(resume_iteration _ a b R Code Run)as(y & Step & Frame & T & Guard).
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
exists x,y,j;refine(conj Past(conj On(conj Step(conj _ (conj T(conj (eq_sym Frame)(conj W _))))))).
- destruct(frame_loop_enter next Next)as(v & _ & _ & Pos).
unfold enters_loop in On|-*;rewrite Guard,T,Tick.
change(eval(dec_clock x)frame_guard)with(eval x frame_guard).
rewrite (proj2(N.eqb_neq _ _)Pos).
destruct(frame_loop_enter x ltac:(exact On))as(w & G & NW & _).
rewrite G in On|-*.
apply Bool.andb_true_iff in On;apply Bool.andb_true_iff;split;[exact(proj1 On)|reflexivity].
- right;split;[exact(dispatch_not_cleanup _ _ _ _ j R Code Run)|].
destruct(dispatch_route_exact _ _ R)as(pc & Pc & ->).
exists pc,op;refine(conj Pc(conj Fetch(conj _ (conj _ I)))).
+ intro Early;apply Price;right;left;exact Early.
+ intro Short;apply Price;right;right;exact Short.
Qed.
End Qz2847.

Module Qz2848.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz2846 Qz2847 Qz2834 Qz27f8 Qz2068 Qzd62 Qz3 Qz1c5 Qz1c6 Qzf43 Qzf Qz17 Qz2a3 Qz90 Qz11d3 Qz10 Qz1911 Qz7e Qz5 Qz1d Qzc.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma exact_reads (start sys head:S) cut codes:
let main:=function_body guestFn_process_unchecked_system_transaction in
code start=guest_table ->mapped head ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
(forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
switch_writer codes (dec_clock x)y j ->RH y) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first codes head cut.
Proof.
intros main C Mh Sys Path Read;split.
- intros a b Hit Done Run End Origin _ _ _.
destruct(exact_cleanup_switch head a b Mh Hit Done Run Origin)
as(x & y & j & Pr & On & Step & Next & Time & Frame & Work & Clean).
exact(read_frame bs pl rows n bo arr tx log builder msg fence first y b Frame
(Read x y j Pr On Step Next (eq_trans Time End) Work (or_introl Clean))).
- intros a b op Hit Fetch Run End Origin _ _ In.
assert(Recover:~priced_stack_at a op ->RH b).
{ intro Price.
destruct(exact_dispatch_switch start sys head a b op codes C Sys Path Hit Fetch Run Origin In Price)
as(x & y & j & Pr & On & Step & Next & Time & Frame & Work & Case).
exact(read_frame bs pl rows n bo arr tx log builder msg fence first y b Frame
(Read x y j Pr On Step Next (eq_trans Time End) Work Case)). }
split;[intros _ _ _ _ No _;exact(proj1(Recover No))|intros _ _ _ _ _ No;exact(proj2(Recover No))].
Qed.
End Residual.
End Qz2848.

Module Qz2849.
Import Qz24f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz26b2 Qz26b1 Qz2834 Qz2068 Qz3 Qz1 Qz159 Qz13c0 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz4be Qzf43 Qzf Qz2a3 Qz2c4 Qz10 Qz1911 Qz19d Qz7e Qz50 Qz10f1 Qz5f2 Qz1a3 Qz5 Qz1d Qzc Qz1d5b Qz1221.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import SourceSemantics.
Import Qz24f0 Qz2312 Qz250 Qz22f6 Qz2094 Qz1911 Qz13ff Qz1402 Qzed6 Qzed7.
Import Qz17 Qz190e Qz2819 Qz1be8 Qz231f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma switch_launch (s t:S) j:
mapped s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->
switch_writer after_destruct_reads s t j ->
cleanup_step s t j \/record_launch s t.
Proof.
intros M Run W [Finish|(NC & pc & op & Pc & Fetch & NE & NS & Bytes)];[now left|right].
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(q & u & byte & k & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W NC Pc)as Site.
set(en:=frame_call_state(before_selection s)pc)in *.
assert(Early:~early_dispatch_exit en op)by exact NE.
assert(Short:~short_stack_at en op)by exact NS.
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes.
unfold after_destruct_reads in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros [Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] & J)|([] & Sw)]]]]];try (cbn[jump_byte extended_swap_byte]in *;lia).
exact(launch_outside_stack_effect op Launch Test).
Qed.
End Qz2849.

Module Qz284a.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qzf61 Qzdb Qz950 Qz843 Qz2061 Qz13d2 Qz13cd Qz1f52 Qz150 Qz46 Qz1c5 Qz1c6 Qz2e3 Qzd8a Qzf43 Qzf Qz1100 Qz13a3 Qz2c4 Qz1c3f Qz1b10 Qz84d Qz2cd Qz2db Qz1b08.
Import Qz282f Qz51 Qz50.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition published_mark (s:S):Prop:=
forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->saved_mark s r.

Lemma published_data (s t:S):memory_globals t=memory_globals s ->published_mark s ->published_mark t.
Proof.
intros Eq Old;unfold published_mark,saved_mark,gas_cell.
rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);exact Old.
Qed.

Lemma publish_mark (entry final t:S) child cr sp prev:
w2n cr+104<=w2n child ->w2n sp<=w2n prev ->
gas_cell entry cr 48=panSem.Word sp ->gas_cell entry cr 8=panSem.Word prev ->
FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) ->
observed_equal entry final child cr ->memory_globals t=memory_globals final ->published_mark t.
Proof.
intros Gap Bound Saved Link C Obs Back;apply(published_data final t Back).
intros r R;rewrite C in R;injection R as <-;right.
change(w2n(theWord(gas_cell final cr 48))<=w2n(theWord(gas_cell final cr 8))).
assert(K:forall i,i<64 ->i<>32 ->gas_cell final cr i=gas_cell entry cr i).
{ intros i B D;exact(Obs _(band_observes_link child cr cr i Gap (or_introl eq_refl) B D)). }
rewrite !K by lia;rewrite Saved,Link;exact Bound.
Qed.
End Qz284a.

Module Qz284b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdb Qz3 Qz1 Qz1ac6 Qz1ac5 Qz1ac4 Qz17 Qz1b0a Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.


Definition deletion_extent {F}(s:state 64 F) ev:Prop:=
forall top,heap_ptr_at s top ->forall b len,relocated_segment s ev b len ->
24<=len /\w2n b+len<=w2n top.

Lemma ready_extent {F}(s:state 64 F) ev tab k n o c size stride:
gas_cell s ev 136=panSem.Word tab ->deletion_ready s tab k n o c size stride ->
deletion_extent s ev.
Proof.
intros Pub (keys & nodes & ord & pos & next & root & tag & cap & (_ & Head & Lay & _) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
top Ptr b len (d & x & y & z & q & Sl & K0 & N0 & O0 & C0 & Bound & Low & -> & End).
rewrite Pub in Sl;injection Sl as <-.
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ks)in K0;injection K0 as <-.
rewrite(proj2 Ns)in N0;injection N0 as <-.
rewrite(proj2 Os)in O0;injection O0 as <-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C0;injection C0 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Place as[(_ & _ & _ & _ & A & _)|(_ & A & B & hp & H & U & _)].
- change(w2n heap_limit)with scratchStart in A;lia.
- unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End Qz284b.

Module Qz284c.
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
Import Qz2830 Qz284b Qz1b10 Qz1b08 Qz1b09 Qz162 Qz1b0a Qz1aec Qz67b Qzdb Qz1ac6 Qz1ab6 Qz3 Qz5 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma ordered_active_sep (s:state 64 HostMemory) ev rec tail:
packets_ordered s ((ev,rec)::tail) ->full_packet s ev rec ->tail_full s tail ->
active_sep s ev tail.
Proof.
intros (_ & Order) (tab & ok & on & oo & oc & size & stride & Pub & R & (Lo & ON & NK & KT & _) & _) Tl
tab0 st Tab St Sm p r b len I Rel a (Base & Bound).
rewrite Pub in Tab;injection Tab as <-.
destruct(ready_stride _ _ _ _ _ _ _ _ R)as(S8 & SB).
rewrite S8 in St;injection St as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst st.
destruct(Tl p r I)as(d & k & n & o & c & z & w & Pd & Rd & _).
assert(Low:w2n a+8<=scratchStart).
{ destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (hp & Hp & _ & Limit) & _).
pose proof(ready_extent s p d k n o c z w Pd Rd hp Hp b len Rel)as(_ & End).
change(w2n hp<=scratchStart)in Limit;lia. }
intros keys nodes ord cap K N O C Small.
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

assert(Seg:relocated_segment s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _ (conj eq_refl _))))))));lia. }
pose proof(Order _ _ (or_introl Seg) p r I b len (or_introl Rel))as Earlier.
unfold seg_apart;repeat split;left;lia.
Qed.
End Qz284c.

Module Qz284d.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz1b12 Qz1b68 Qz2737 Qz21b6 Qz2830 Qz284c Qzdb Qz13cd Qz1b09 Qz2e3 Qzd8a Qz1c9b Qz13a3 Qz1b10 Qz1c40 Qz1c99 Qz1b90 Qz2cd Qz2db.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Definition packet_placement (t:S) ev rec :=
exists l,bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l.

Lemma launch_reassemble (start s t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
launch_result s t ev rec ->banked_launch_head start t ->ordered_head t ->
packet_state t ev rec tail ->parked_packets t tail ->
reserved_chain t bs tx msg fence first ((ev,rec)::tail) ->
packet_placement t ev rec ->
(~active_child t ev ->~packet_loss_shape t /\
forall c r,active_child t c ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
full_packet t c r /\packet_placement t c r) ->
reserved_full_head start t bs tx msg fence first /\
forall c r frames,current_chain t c r frames ->frames=tail \/frames=(ev,rec)::tail.
Proof.
intros C N (Obs & _ & Route) Bank Order (Fp & Tl & Sep) Park Res Parent Child.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
destruct Route as[(Et & Ct & _)|(child & fresh & kind & m & Et & Ct & _ & _ & Below & NZ & Link & _)].
- destruct Parent as(l & Place & Slot).
split.
+ exact(reserved_pushed_head start t ev rec tail l bs tx msg fence first Bank
(conj Et(conj Ct Sp))Res Fp Tl Sep Place Slot Park).
+ intros c r frames (E & R & Chain).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-;now left.
- assert(Diff:~active_child t ev).
{ unfold active_child in *;intro E;rewrite Et in E;injection E as <-.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia. }
destruct(Child Diff)as(Empty & Ready).
destruct(Ready child fresh Et Ct)as(Full & l & Place & Slot).
pose proof(spill_child t child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:current_chain t child fresh ((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(tail_full_push t ev rec tail Fp Tl)as All.
split.
+ refine(reserved_pushed_head start t child fresh _ l bs tx msg fence first Bank Ct0 _ Full All
(ordered_active_sep t child fresh _ (proj1(Order _ _ _ Ct0)) Full All) Place Slot
(conj Parent(conj Sep Park))).
destruct Res as(owns & T & Kept);exists owns;split;[exact T|].
intros p r [Pair|I] b len Rel.
* injection Pair as <- <-;exfalso;apply Empty;exists child;split;[exact Et|left;exists b,len;now left].
* exact(Kept p r I b len Rel).
+ intros c r frames (E & R & Chain).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t child fresh _ Ch _ Chain)as Eq;injection Eq as <-;now right.
Qed.
End Qz284d.

Module Qz284e.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qzf61 Qz2830 Qz2061 Qz13d2 Qz13cd Qz1f52 Qz150 Qz46 Qz1c5 Qz1c6 Qz2e3 Qzd8a Qzf43 Qzf Qz1100 Qz13a3 Qz2c4 Qz1c3f Qz1b10 Qz50 Qz84d Qz2cd Qz2db Qz1b08.
Import Qz2737 Qz21b6 Qz2247 Qz1b00.
Import Qz282f.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2831.
Import Parameters.

(* The gas proof already identifies the resumed caller or the exact
   published link. Only the packet headers require a new observation. *)
Lemma ordered_launch (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->launch_result s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~active_child t ev ->~packet_loss_shape t /\forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->saved_mark t r) ->ordered_head t.
Proof.
intros C N Pack Old (Obs & _ & Route) Cells Fresh.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(packet_headers_preserved s t ev rec Fr (proj1 Pack) Cells)as Parent.
destruct Route as[(Et & Ct & _)|(child & fresh & kind & msg & Et & Ct & _ & _ & Below & NZ & Link & _)].
- intros e top rest (E & R & Chain).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & _ & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
pose proof(proj1(proj2 Pack))as Full.
split;[|exact(nested_mark_transport s t ev rec tail root stack N Obs (proj2(Old ev rec tail C)))].
apply(packets_ordered_back s t _ (proj1(Old ev rec tail C))).
intros p r [Pair|I].
+ injection Pair as <- <-;exact Parent.
+ destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fp).
exact(parked_allocations_high s t ev p r High Fp Above (Full p r I)).
- assert(Diff:~active_child t ev).
{ unfold active_child in *;intro E;rewrite Et in E;injection E as <-;lia. }
refine(ordered_push s t ev rec tail root stack child fresh kind msg C N Pack Old Et Ct (proj2(Fresh Diff) fresh Ct) NZ Link Obs Parent _).
intros b len Alloc;apply(proj1(Fresh Diff)).
+ exists child;split;[exact Et|left;exists b,len;exact Alloc].
Qed.
End Qz284e.

Module Qz284f.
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
Import Qz472 Qz2735 Qz2737 Qz3 Qz1 Qz2cb Qz2df Qz13d2 Qz13cc Qzfad Qz1bf Qz46 Qz2b2 Qze5 Qzd8a Qz473 Qz17 Qz90 Qz10 Qz7e Qz50 Qz45c Qz1919 Qz5 Qz1cd2 Qzc Qz2d4 Qzed0.
Import Qz284a.
Import Qz284d Qz64 Qzdb.
Import Qz1b67 Qz13a3.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Import Qz2738 Qz21b6 Qz284e Qz2830 Qz2831 Qz1b10 Qz1c3f Qz1b13 Qz1b09 Qz162 Qz1b00 Qz13a3 Qz2e3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz13ce.
Definition caller_placement (t:S) ev rec :=
packet_placement t ev rec /\ (active_child t ev ->executing_stack_state t ev rec) /\
(~active_child t ev ->forall base stack tail,nested_frames base stack ((ev,rec)::tail) ->parked_bank(memory t)ev rec tail=true).

Definition frozen_launch (a y:S) ev :=
forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory y p=memory a p.

Definition launch_evidence (s t:S) ev rec :=
launch_result s t ev rec /\ caller_placement t ev rec /\ frozen_launch s t ev /\ (~active_child t ev ->~packet_loss_shape t).
Definition launch_history (s t:S):Prop :=
ordered_head t /\ forall ev rec tail,current_chain s ev rec tail ->launch_evidence s t ev rec.

Theorem launch_order_dispatch op main(start a out:S)ev rec tail root stack hp:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state a ev rec tail ->ordered_head a ->heap_ptr_at a hp ->scratchStart<=w2n rec ->
List.In op [240;241;242;244;245;250] ->
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return r),y) ->
launch_result a y ev rec /\caller_placement y ev rec /\frozen_launch a y ev /\(~active_child y ev ->~packet_loss_shape y /\published_mark y)) ->
(forall h y exn,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
launch_fault a y ev rec /\caller_placement y ev rec /\frozen_launch a y ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->ordered_head out /\launch_evidence a out ev rec.
Proof.
intros C N Pack Old Hp Low Kind Site Fetch M Fe Gap Success Failed Call.
enough(Aux:caller_placement out ev rec /\frozen_launch a out ev /\ (~active_child out ev ->~packet_loss_shape out /\published_mark out)).
{ destruct Aux as(Placed & Aux).
pose proof(activation_credit_dispatch op main start a out ev rec Kind Site Fetch M Fe Gap
(fun h y r V E R=>proj1(Success h y r V E R))
(fun h y ex V E R=>proj1(Failed h y ex V E R)) Call)as Meter.
exact(conj(ordered_launch a out ev rec tail root stack C N Pack Old Meter (proj1 Aux) (proj2 Aux))
(conj Meter(conj Placed(conj(proj1 Aux)(fun Lost=>proj1(proj2 Aux Lost)))))). }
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
change(caller_placement (state_frame z) ev rec /\frozen_launch a (state_frame z) ev /\ (~active_child (state_frame z) ev ->~packet_loss_shape (state_frame z) /\published_mark (state_frame z))).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
- destruct(handler_exception_gen main start en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:launch_fault a z ev rec /\caller_placement z ev rec /\frozen_launch a z ev).
{ change(launch_fault a (state_frame z) ev rec /\caller_placement (state_frame z) ev rec /\frozen_launch a (state_frame z) ev).
rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Bad & ((l & Pl & Slot) & Still & _) & Keep).
destruct Bad as(Ez & Cz & Bz & Obs & Len & Pay).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(caller_placement (state_frame out) ev rec /\frozen_launch a (state_frame out) ev /\ (~active_child (state_frame out) ev ->~packet_loss_shape (state_frame out) /\published_mark (state_frame out))).
rewrite End;split.
{ change(caller_placement u ev rec).
split.
2:{ split.
2:{ intro No;apply False_ind;apply No;unfold active_child;rewrite Keys by(now left);exact Ez. }
intros _;exact(executing_stack_exception entry u ev rec err v Mz Fe Gap (Still Ez) Arg Exec). }
assert(Same:forall i,List.In i [8;88;232] ->gas_cell u ev i=gas_cell z ev i).
{ intros i I;unfold gas_cell;apply Words;split.
- intros off Off SameAddr;apply offset_equal in SameAddr;change(dimword 64)with 18446744073709551616 in *;
cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap). }
split.
+ intros p Own High;rewrite <-(Keep p Own High);apply Words.
exact(cell_handler_outside a ev rec hp p (full_pair a ev rec (proj1 Pack)) Fe Hp Low Own).
+ intros No;exfalso;apply No;change(active_child u ev);unfold active_child.
rewrite Keys by(now left);exact Ez.
Qed.
End Qz284f.

Module Qz2850.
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

Import Qz2739 Qz2098 Qz20b5 Qz273d Qz2733 Qz2738 Qz276e Qz2737 Qz1979 Qz21b3 Qz20fe Qz2097 Qz21c1 Qz1a55 Qz27ad Qz27ce Qz2430 Qz1f41 Qz1f55 Qzd62 Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf42 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz2ff Qz60f Qz10 Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz190e Qz1d Qzc Qz9ec Qz5f.
Import Qz27f2 Qz27f3 Qz2435 Qz21ae Qz23f7 Qz27c2 Qz235d Qz27f1 Qz277d Qz473 Qz2063.
Import Qz13ce Qz113c Qzfad Qz90.
Import Qz27f4 Qz284f Qz21b6 Qz2831 Qz2830 Qz22f6 Qz2e3 Qz13a3 Qz1b10 Qz162 Qz1b90 Qz1b19 Qz13d6 Qz1c3f.
Import Qz284a.
Import Qz284d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem ordered_activation_dispatch lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->metered_head x ->ordered_head x ->
record_launch (dec_clock x) y ->
(forall en (b:word 8) h z r ev rec tail,
(exists pc,en=frame_call_state(before_selection(dec_clock x))pc) ->
reached frame_iteration (dec_clock x) frame_dispatch_call en ->state_frame en=state_frame x ->
List.In(w2n b)[240;241;242;244;245;250] ->
current_chain x ev rec tail ->placed_frame_buffer x ev ->
reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
caller_placement z ev rec /\frozen_launch en z ev /\(~active_child z ev ->~packet_loss_shape z /\published_mark z)) ->
launch_history x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena
(base & credit & (_ & e & q & A & _ & Al & _) & _) Old
(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End) Rule.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buffer & _).
pose proof(proj1 Live)as(E & R & _).
unfold active_child in E,A;rewrite E in A;injection A as <-.
assert(C:current_chain x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep)) ev rec tail C)as((l & X) & _).
pose proof(xinv_data x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof Arena as(hp & fp & sp & (Hp & _) & _).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys
(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Pr)))).
enough(Facts:ordered_head u /\launch_evidence en u ev rec).
{ split;[exact(ordered_frame u y End(proj1 Facts))|].
intros e2 r2 rest (E2 & R2 & _).
rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
change(launch_evidence (state_frame x)(state_frame y) ev rec);rewrite End;exact(proj2 Facts). }
refine(launch_order_dispatch (w2n b) frame_dispatch_call en en u ev rec tail root stack hp
(conj E(conj R(spill_chain_memory x en ev rec _ eq_refl Spill))) Nest (proj1(proj2 Xe))
(ordered_frame x en eq_refl Old) Hp (executing_stack_floor x ev rec Live) Bytes
(reached_root _ _) Fetch Mx Fr Gap _ _ Call).
all:intros h z v Hit H Body;
pose proof(launch_outcome start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out;
pose proof(Rule en b h z _ ev rec tail (ex_intro _ pc eq_refl) Site eq_refl Bytes C Buffer Hit H Body)as Keep.
- exact(conj Out(Keep(or_introl(ex_intro _ v eq_refl)))).
- destruct(Keep(or_intror(ex_intro _ v eq_refl)))as(Pl & Hot & _).
exact(conj(Out eq_refl)(conj Pl Hot)).
Qed.
End Cleanup.
End Qz2850.

Module Qz2851.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz253f Qz231f Qz21b3 Qz2063 Qz21b0 Qz242f Qz22f6 Qz1f4f Qz25be Qz230d Qz230e Qz1f41 Qz25c0 Qz25ce Qz25bf Qz25e4 Qzdb Qz1b09 Qz2e3 Qzd8a Qz17 Qz1c99 Qz1b90 Qz2cd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition packet_header_change (s t:S) p:Prop:=
gas_cell t p 88<>gas_cell s p 88 \/gas_cell t p 136<>gas_cell s p 136 \/
(exists tab i,gas_cell s p 136=panSem.Word tab /\List.In i [32;40;48;80] /\gas_cell t tab i<>gas_cell s tab i) \/
(exists l i,gas_cell s p 88=panSem.Word l /\List.In i [0;16] /\gas_cell t l i<>gas_cell s l i).

Lemma header_change_needed (s t:S) p prev bs pl tx msg fence first:
reserved_chain s bs tx msg fence first [(p,prev)] ->full_packet s p prev ->
reserved_log s bs tx msg fence first p ->~suspended_loss s p msg ->
(parked_cache_overlap t p msg ->cache_step s t pl bs msg) ->suspended_loss t p msg ->packet_header_change s t p.
Proof.
intros Single Pk Log Clear Step Bad.
apply NNPP;intro No.
pose proof Pk as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(L:gas_cell t p 88=gas_cell s p 88)by(apply NNPP;intro N;apply No;now left).
assert(T:gas_cell t p 136=gas_cell s p 136)by(apply NNPP;intro N;apply No;right;now left).
assert(D:forall i,List.In i [32;40;48;80] ->gas_cell t tab i=gas_cell s tab i).
{ intros i I;apply NNPP;intro N;apply No;right;right;left;exists tab,i;auto. }
assert(V:forall l i,gas_cell s p 88=panSem.Word l ->List.In i [0;16] ->gas_cell t l i=gas_cell s l i).
{ intros l i Sl I;apply NNPP;intro N;apply No;right;right;right;exists l,i;auto. }
destruct Bad as[Conflict|(l & Sl & Tiny)].
- destruct(Step Conflict)as(hp & ws & item & next & Ptr & Live & Loc & Carry & New).
refine(cache_carry_packet s t bs pl tx msg fence first p prev [] hp ws item next Ptr Single Log Live Loc
(fun C=>Clear(or_introl C)) Carry New _ Conflict).
intros b len [Seg|(l & cap & Sl & Data & Size & Rest)].
+ left;exact(relocated_back_five s t p tab b len Name T D Seg).
+ right;exists l,cap;rewrite L in Sl;rewrite V in Data,Size by(cbn;auto);auto.
- rewrite L in Sl;rewrite V in Tiny by(cbn;auto);apply Clear;right;exists l;auto.
Qed.

Definition launch_damage (s t:S) pl bs p:Prop:=
cache_header_write s t pl bs \/packet_header_change s t p \/
(~active_child s p /\forall r,~parked_edge s r p).

Theorem launch_damage_needed start (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb p:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
suspended_clear s msg ->suspended_loss t p msg ->launch_damage s t pl bs p.
Proof.
intros EqWs Cs (((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain)
Read ((Logs & _) & Clean & Capacity) Clear Loss.
destruct(classic(cache_header_write s t pl bs))as[Change|No];[now left|right].
assert(Step:parked_cache_overlap t p msg ->cache_step s t pl bs msg).
{ intros(w & next & _ & _ & _ & _ & New & _).
destruct Cs as(ws & item & _ & _ & PW & Placed & Loc & (Cache & _) & _).
pose proof Cache as(hp & Ptr & _ & _ & _ & K & (_ & At) & _ & Base & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
rewrite EqWs,K in Kw;injection Kw as <-.
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in At;rewrite Id in At;injection At as ->.
assert(Same:item=next).
{ apply(descriptor_same s t ws item next Cache New).
intro Ch;apply No;exists ws,item;auto 8. }
subst next;exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
assert(C:current_chain s e top tail)by exact(conj Act(conj Cur Spill)).
destruct(Full e top tail C)as((l & _ & (Active & Tf & _) & _) & _).
destruct(Chain e top tail C)as(owns & T & R).
destruct(classic(active_child s p))as[A|Not].
- left;unfold active_child in Act,A;rewrite Act in A;injection A as <-.
refine(header_change_needed s t e top bs pl tx msg fence first _ Active (Logs e Act) _ Step Loss).
+ exists owns;split;[exact T|];intros q v [Eq|[]];injection Eq as <- <-;apply R with(r:=top);now left.
+ intros[Bad|(v & V & Tiny)];[exact(Clean e Act Bad)|].
destruct Active as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (u & d & _ & _ & Sl & (D & _) & _) & _).
rewrite V in Sl;injection Sl as <-;exact(Capacity e Act v d V D Tiny).
- destruct(classic(exists r,parked_edge s r p))as[(r & Park)|None].
2:{ right;split;[exact Not|intros r H;apply None;now exists r]. }
left;pose proof Park as(ev & rec & fs & (A & B & Ch) & Edge).
unfold active_child in Act;rewrite Act in A;injection A as <-;rewrite Cur in B;injection B as <-.
pose proof(chain_determined s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(saved_position root stack e top fs r p N Edge)as(prev & I & _).
refine(header_change_needed s t p prev bs pl tx msg fence first _ (Tf p prev I)
(proj2(proj2(proj1(Read r p Park)))) (Clear r p Park) Step Loss).
exists owns;split;[exact T|];intros q v [E|[]];injection E as <- <-;apply R with(r:=prev);now right.
Qed.

Lemma classified_launch (start a y:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r0 p:
mapped a ->record_launch (dec_clock a) y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
reserved_full_head start a bs tx msg fence first ->readable_saved bs tx msg fence first a ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head a bs pl rows n bo arr tx log buf address msg fence first lo ->
suspended_clear a msg ->parked_edge y r0 p ->suspended_loss y p msg ->
launch_handler (dec_clock a) y (fun _ h t _=>
parked_edge t r0 p /\suspended_loss t p msg /\suspended_writer h t pl bs msg r0 p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage a t pl bs p).
Proof.
intros M Launch Post Res Saved Cs Good Clear Edge Loss.
destruct(suspended_launch start a y bs pl rows n bo arr tx log buf address msg fence first lo r0 p
M Launch Post Res Saved Clear Edge Loss)
as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & (Park & Damage & Writer & Eq) & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj (conj Park(conj Damage(conj Writer(conj Eq _)))) Suffix))))))))).
refine(launch_damage_needed start a t bs pl rows n bo arr tx log buf address msg fence first lo kb p _ Cs Res Saved Good Clear Damage).
rewrite Eq,(f_equal globals En:globals h=globals a);reflexivity.
Qed.
End Qz2851.

Module Qz2852.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf61 Qz2851 Qz230d Qz230e Qz25ce Qz2387 Qzdb Qz46 Qze5 Qz1b09 Qz2e3 Qz13a3 Qz2cd Qz1b08.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition deletion_header_change (s t:S) p:Prop:=
gas_cell t p 136<>gas_cell s p 136 \/
exists tab i,gas_cell s p 136=panSem.Word tab /\List.In i [32;40;48;80] /\gas_cell t tab i<>gas_cell s tab i.

Lemma older_headers (s t:S) ev p prev:
above_active_frame s t ev ->frame_record p ->w2n ev+280<=w2n prev ->
full_packet s p prev ->~packet_header_change s t p.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _).
specialize(Above l L).
change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->gas_cell t q i=gas_cell s q i).
{ intros q i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros[Bad|[Bad|[(u & i & U & I & Bad)|(u & i & U & I & Bad)]]].
- apply Bad;apply High;lia.
- apply Bad;apply High;lia.
- rewrite Tab in U;injection U as <-;apply Bad;apply High;cbn in I;lia.
- rewrite L in U;injection U as <-;apply Bad;apply High;cbn in I;lia.
Qed.

Lemma pushed_damage (s t:S) ev rec tail root stack child next r p pl bs:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
current_chain t child next ((ev,rec)::tail) ->upper_switch s t ev rec ->
parked_edge t r p ->launch_damage s t pl bs p ->
cache_header_write s t pl bs \/ (r=next /\p=ev /\deletion_header_change s t ev).
Proof.
intros C N Full (Act & Cur & Spill) (Hi & _ & Log & Slots)
(ch & cr & rest & (A & B & Sp) & Edge) [Cache|Damage];[now left|right].
rewrite Act in A;injection A as <-;rewrite Cur in B;injection B as <-.
pose proof(chain_determined t child next _ Spill _ Sp)as Same;injection Same as <-.
destruct Edge as[Eq|Older].
- injection Eq as <- <-;split;[reflexivity|split;[reflexivity|]].
destruct Damage as[[Bad|[Tab|[Cell|(l & i & L & I & Lost)]]]|(No & _)].
+ exfalso;apply Bad;apply Slots;now left.
+ now left.
+ now right.
+ exfalso;apply Lost;apply(Log l L);cbn in I;lia.
+ exact(False_rect _ (No(proj1 C))).
- exfalso;destruct Damage as[Change|(_ & No)].
+ destruct(saved_position root stack ev rec tail r p N Older)as(prev & I & _).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap & Fr).
exact(older_headers s t ev p prev Hi Fr Gap (Full p prev I) Change).
+ apply(No r);exists ev,rec,tail;auto.
Qed.
End Qz2852.

Module Qz2853.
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
Import Qz239d Qz238b Qz239a Qzdb Qz2b0 Qz2a5 Qz13ce Qzd91 Qz150 Qz46 Qz2b2 Qze5 Qzd8a Qz1b1a Qz4aa Qz17 Qzdc8 Qz2b4 Qzef7 Qz2ff Qz2e4 Qzf54 Qzecc Qz7e Qz50 Qz51 Qz4b7 Qzeba Qz1a3 Qz5 Qz1d Qz96d Qzf53 Qz5f.
Import Qz284a Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma quiet_upper_mark input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->quiet_generic_arguments s ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
published_mark t /\~active_child t ev /\forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:separated_records ev rec [])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(saved_transfer_launch s t ev rec [] empty (proj1 Ms) Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
destruct(output_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:continuation_word en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(resume_output_marks begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell site msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }

assert(Q:quiet_transfer entry msg).
{ exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell (Qt Quiet)). }
destruct(quiet_start_links input ctxt s0 k entry final child cr msg out D
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive & CurF & Watch & _).
split.
{ refine(publish_mark entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold has_word;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold gas_cell;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold active_child in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as <-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite (Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite frame_slot_offset in H by lia;lia.
Qed.

Lemma quiet_upper input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->quiet_generic_arguments s ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
exact(proj2(proj2(quiet_upper_mark input ctxt s0 k s t ev rec D Root Ms Ga Fr0 Gap0 Stack Quiet Run))).
Qed.
End Qz2853.

Module Qz2854.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz223c Qz2852 Qz2248 Qz223e Qz1b19 Qz46 Qz13a3 Qz1b00 Qz51 Qz5 Qz162.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma setup_deletion (s pre en t:S) ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
memory_globals pre=memory_globals en ->
(forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory en a) ->~deletion_header_change s t ev.
Proof.
intros Nest X Hp Hi Ok Data Upper.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Packet:forall a,owned_packet_cell s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(reject_watch_seed s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls & _ & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_ & Hand & _).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }

pose proof(proj1(proj1(proj2 X)))as(tab & k & nod & ord & cap & size & stride & Tab & _ &
(A & B & C & D & E) & _ & Above & _).
destruct Fr as(Floor & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall a,owned_packet_cell s ev a ->w2n rec<=w2n a ->w2n a<=w2n ev+136 ->
scratchStart<=w2n a ->memory t a=memory s a).
{ intros a Own Low High F.
rewrite (Upper a Low),<-(f_equal fst Data:memory pre=memory en);[exact(Packet a Own F)|].
intros i I Eq;subst a;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;cbn in I;lia).
cbn in I;lia. }
intros[Lost|(u & i & U & I & Lost)].
- apply Lost;apply Keep.
+ left;exists tab;split;[exact Tab|right;now left].
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Tab in U;injection U as <-.
assert(Small:i<=80)by(cbn in I;lia).
assert(Off:w2n(tab+n2w i)%w=w2n tab+i)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply Lost;apply Keep;try lia.
left;exists tab;split;[exact Tab|right;right;left;lia].
Qed.
End Qz2854.

Module Qz2855.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz1cba Qz239c Qz242f Qz2248 Qz1f41 Qz25c0 Qz25bf Qz2387 Qz13ce Qz2e3 Qzd8a Qz1c3f Qz51 Qz1c99 Qz2cd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma prefix_parked_clear (start s pre t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
suspended_clear s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
executing_stack_state s ev rec ->executing_stack_state pre ev rec ->
upper_switch s pre ev rec ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
memory_globals pre=memory_globals t ->memaddrs t=memaddrs pre ->be t=be pre ->
suspended_clear t msg.
Proof.
intros (((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain) Read Clear
(ws & item & L & _ & _ & _ & Loc & Prefix & _) ((A & C & _) & _) ((Et & Ct & _) & _) Up (_ & _ & Cache)
Eq D B r p (e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge) Loss.
unfold active_child in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
pose proof(f_equal snd Eq:globals pre=globals t)as G.
pose proof(f_equal fst Eq:memory pre=memory t)as Mem.
rewrite G in Et,Ct;rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:current_chain s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(upper_spill s pre ev rec tail root stack Cs N Up)as U.
pose proof(spill_chain_memory pre t ev rec _ (eq_sym Mem) U)as V.
pose proof(chain_determined t ev rec _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp & Ptr & _).
pose proof(live_cache_same pre t ws item (proj1(Cache ws item kb Prefix)) (eq_sym Eq) D B)as New.
refine(suspended_carry s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge _
(Chain ev rec tail Cs) Read Clear Ptr Live Loc _ New Loss).
- intros q High;rewrite <-Mem;exact(proj1 Up q High).
- intros X Away _;exact Away.
Qed.
End Qz2855.

Module Qz2856.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz13cf Qzdb Qz13ce Qz13a3 Qz96b Qz2cd Qz1b67.
Open Scope N_scope.
Import ListNotations.

Lemma popped_bank {F} (s t:state 64 F) ev rec tail base stack:
nested_frames base stack ((ev,rec)::tail) ->executing_stack_state s ev rec ->
parent_push_fits s ev ->
(forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i) ->
parked_bank(memory t)ev rec tail=true.
Proof.
intros Nest ((E & _ & _ & b & h & c & fp & top & B & H & C & Size & Lim & Floor & Gap & _) &
(b' & c' & ptr & B' & C' & _ & Bound & Side) & _) Fits Keep.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-.
unfold parent_push_fits,cell_nat in Fits;rewrite H,C in Fits;cbn in Fits.
rewrite <-(Keep 8 ltac:(cbn;auto)) in B.
rewrite <-(Keep 16 ltac:(cbn;auto)) in H.
rewrite <-(Keep 232 ltac:(cbn;auto)) in C.
unfold parked_bank;apply Bool.andb_true_iff;split.
- exact(proj2(proj2(active_bank_from_fields t base stack ev rec tail b h c ptr Nest B H C Gap Side Size Lim Bound))(proj1 Fits)).
- apply N.leb_le;change(scratchStart<=w2n(theWord(gas_cell t ev 8)));rewrite B;exact Floor.
Qed.
End Qz2856.

Module Qz2857.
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
Import Qz21c2 Qz1cc4 Qz21c5 Qz1f53 Qz2247 Qz21b1 Qz21b3 Qz2089 Qz21c6 Qz223e Qz1f41 Qzd62 Qz1b19 Qz1a85 Qz2016 Qz1f52 Qz46 Qze5 Qzd8a Qzd57 Qz1bed Qz13a3 Qz90 Qz1b00 Qz1b90 Qzf0b Qz5 Qz223c Qz2da Qz1c32.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz162 Qz284f Qz2248 Qz21b6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context (s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack ((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:heap_ptr_at s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma frozen_rejection:
rejection_tail pre t ev ->frozen_launch s t ev /\active_child t ev.
Proof.
intros Tail.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\active_child t ev).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away (proj1 Ok rec x Fr Gap Cls Hand Cell))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj2(Keep (ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma frozen_publication:
(forall q,w2n rec<=w2n q ->(forall i,List.In i [144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->frozen_launch s t ev.
Proof.
intros Upper q Own High.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
destruct(reject_watch_seed s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_ & Hand & _ & Low & _).
rewrite Upper by (first [exact Low|intros i I;apply Away;cbn in I|-*;tauto]).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))).
Qed.
End Prefix.
End Qz2857.

Module Qz2858.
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
Import Qz21c2 Qz1cc4 Qz21c5 Qz1f53 Qz2247 Qz21b1 Qz21b3 Qz2089 Qz21c6 Qz223e Qz1f41 Qzd62 Qz1b19 Qz1a85 Qz2016 Qz1f52 Qz46 Qze5 Qzd8a Qzd57 Qz1bed Qz13a3 Qz90 Qz1b00 Qz1b90 Qzf0b Qz5 Qz223c Qz2da Qz1c32.
Import Qz2856 Qz96b Qz13ce.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz162 Qz284f Qz2248 Qz21b6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzdb Qz1b12 Qz1b14 Qz284d Qz1d6d.
Lemma watched_placement (s t:S) ev rec tail l:
frame_record ev ->w2n rec+104<=w2n ev ->xinv ev rec tail l s ->
(forall a,copy_clear ev rec a ->handler_outside ev rec a ->
(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->
cellP s ev rec a(memory s a) ->cellP t ev rec a(memory s a)) ->
frozen_launch s t ev ->caller_placement t ev rec.
Proof.
intros Fr Gap (Stack & (Full & _) & Pl & L) Watch Keep.
destruct Fr as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Full as(tab & keys & nodes & ord & cap & size & stride & Name & _ &
(Ord & Node & Keys & Low & _) & (log & data & count & lim & Log & _ & _ & Fit & _) & Bound & Before & _).
rewrite L in Log;injection Log as <-.
specialize(Before l L).
assert(H:w2n rec+104<=w2n l)by lia.
assert(Slot:gas_cell t ev 88=panSem.Word l).
{ unfold gas_cell;rewrite Keep;[exact L|left;exists tab;split;[exact Name|now left]|].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Window:forall a,w2n rec+104<=w2n a ->w2n a+8<=w2n l+24 ->cellP t ev rec a(memory s a)).
{ intros a A B.
assert(Dist:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I Eq;subst a;rewrite frame_slot_offset in B by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply Watch.
- unfold copy_clear,kept_class,operand_untouched;repeat split;try lia;
try (apply Dist;lia);intros i I;apply Dist;cbn[List.In]in I;intuition lia.
- split;[intros i I;apply Dist;cbn[List.In]in I;intuition lia|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Dist;unfold refund_frame_fields in I;cbn[List.In]in I;intuition lia.
- split;[exact Stack|split;[|reflexivity]].
intros base c Bb Cc;specialize(Pl base c Bb Cc);lia. }
split.
2:{ pose proof(proj1(Window l H ltac:(lia)))as Live;split;[intros _;exact Live|intro No;exfalso;exact(No(proj1(proj1 Live)))]. }
exists l;split;[|exact Slot].
intros base c Bb Cc.
destruct(Window l H ltac:(lia))as(((_ & _ & _ & b & height & limit & fp & top & W & _ & V & _ & Size & _) &
(bb & cc & sp & B0 & C0 & _ & _ & Side) & _) & _).
rewrite Bb in B0,W;rewrite Cc in C0,V;injection B0 as <-;injection W as <-;injection C0 as <-;injection V as <-.
destruct Side as[Below|Above];[right;lia|].
destruct(N.le_gt_cases (w2n base) (w2n l+16))as[In|After].
- pose proof(proj1(proj2(Window base Above ltac:(lia))) base c Bb Cc);lia.
- assert(F:w2n(l+n2w 16)%w=w2n l+16)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1(proj2(Window (l+n2w 16)%w ltac:(lia) ltac:(lia))) base c Bb Cc);lia.
Qed.

Import Qz2857 Qz64.
Section Prefix.
Context (s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack ((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:heap_ptr_at s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.


Lemma rejected_placement:
rejection_tail pre t ev ->caller_placement t ev rec.
Proof.
intros Tail.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
refine(watched_placement s t ev rec tail l Fr Gap X _ (proj1(frozen_rejection s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp N0 X Hp Hi Ok Tail))).
intros a Clear Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec a Fr Gap Clear Away (proj1 Ok rec a Fr Gap Clear Hand Cell)))).
Qed.

Lemma published_placement:
executing_stack_state pre ev rec ->parent_push_fits pre ev ->
~active_child t ev ->
(forall q,w2n rec<=w2n q ->(forall i,List.In i [144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->
caller_placement t ev rec.
Proof.
intros Live Fit Diff Upper.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
assert(Mid:frozen_launch s pre ev).
{ intros q Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_ & Hand & _ & Low & _).
destruct(reject_watch_seed s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))). }
destruct(watched_placement s pre ev rec tail l Fr Gap X
(fun a Cls Hand _ Cell=>proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)) Mid)as((v & P & V) & _).
assert(Same:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->gas_cell t ev i=gas_cell pre ev i).
{ intros i B A D E;unfold gas_cell;apply Upper.
- destruct Fr as(_ & R & _);change scratchEnd with 2965299200 in R.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j J Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[List.In]in J;intuition lia. }
split.
2:{ split;[contradiction|]. intros _ base st older Nest.
apply(Qz2856.popped_bank pre t ev rec older base st Nest Live Fit).
intros i I;apply Same;cbn[List.In]in I;intuition lia. }
exists v;split;[|rewrite Same by lia;exact V].
intros b c B C;rewrite Same in B,C by lia;exact(P b c B C).
Qed.
End Prefix.
End Qz2858.

Module Qz2859.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz2244 Qz223e Qz1c3b Qz1c39 Qz2245 Qz21b6 Qz223d Qz21bd Qz3 Qz1 Qz1bf Qze5 Qzd8a Qz473 Qz2f0 Qz191 Qz17 Qz946 Qz971 Qz90 Qz2ff Qz60f Qz10 Qzf54 Qz1ca0 Qz7e Qz50 Qz51 Qz255 Qz1919 Qz1a3 Qz5 Qz1d Qzc Qz96d Qzf68.
Import Qz284a.
Import Qz2858 Qz284d.
Import Qz96b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2857 Qz284f Qz2853 Qz2248 Qz223c Qz13ce Qz13a3 Qz162 Qz1b19 Qz23d3 Qz22 Qz46 Qz5f Qz1bed Qz1b00.

Lemma frozen_quiet input ctxt s0 k lower (s h t:S) f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body f)h ->lower<=clock t ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->launch_flow rr ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall pre,evaluate(started_prefix(function_body f),h)=(None,pre) ->parent_push_fits pre ev) ->
evaluate(function_body f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
caller_placement t ev rec /\frozen_launch s t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Stack:forall pre (en:S) rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->launch_flow rr ->
memory_globals pre=memory_globals en ->executing_stack_state en ev rec).
{ intros pre en rr Pre L Data.
apply(executing_stack_data pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qz1b00.owned_packet_cell s ev(ev+n2w 88)%w)as Own.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_ & Hand & _).
destruct(reject_watch_seed s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->launch_flow rr ->
rejection_tail pre t ev ->caller_placement t ev rec /\frozen_launch s t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t)).
{ intros pre rr Pre L Tail.
destruct(frozen_rejection s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre rr Pre L) Tail)as(K & E).
split;[exact(rejected_placement s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre rr Pre L) Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(function_body f)h begin_generic en ->
evaluate(begin_generic,en)=(rr,mid) ->guest_arenas en).
{ intros en mid rr R Eval.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Hit R) ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f))=fst(started_parts(operand_suffix op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target started_mark [] (function_body f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f)))Qz1c39.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as[(value & ->)|(exn & ->)].
- destruct(checked_call_post op0 _ h t value Op0 Args Cut Mh HRun)as(pre & en & mid & flag & post & fin & Prefix & Data & R & E & Q & One & Fp0 & Mp & Tail & Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A & Cur & (empty & Empty) & _).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ refine(Reject pre None Prefix Logic.I _).
exact(rejection_tail_sound h pre en mid post fin t f ev flag value Mh Prefix Data R
(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E Fail) Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Reach.
split.
+ refine(published_placement s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre None Prefix Logic.I) (Stack pre pre None Prefix Logic.I eq_refl) (RoomFit pre Prefix) _ _).
{ unfold active_child;rewrite(f_equal globals Eq:globals t=globals mid);exact(proj1(proj2(quiet_upper_mark input ctxt s0 k en mid ev rec D Reach (path_mapped _ _ _ _ Mh R) Arena Fr Gap St Q E))). }
intros q Low Away;rewrite(f_equal (@memory 64 _) Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(quiet_upper input ctxt s0 k en mid ev rec D Reach (path_mapped _ _ _ _ Mh R) Arena Fr Gap St Q E q Low Away).
+ split.
* refine(frozen_publication s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre None Prefix Logic.I) _).
intros q Low Away;rewrite(f_equal (@memory 64 _) Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(quiet_upper input ctxt s0 k en mid ev rec D Reach (path_mapped _ _ _ _ Mh R) Arena Fr Gap St Q E q Low Away).
* intros _;split;[|exact(published_data mid t (f_equal (@memory_globals _) Eq) (proj1(quiet_upper_mark input ctxt s0 k en mid ev rec D Reach (path_mapped _ _ _ _ Mh R) Arena Fr Gap St Q E)))];intro Bad.
pose proof Arena as(hp0 & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof(proj1(proj2 St))as(base & cap & top & _ & _ & T & Bound & _).
rewrite Sp in T;injection T as <-.
refine(push_no_packet_loss input ctxt s0 k en mid ev rec [] D Reach A Arena
(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp (conj Fit Bound))))) (conj Fr(conj Gap _)) (or_introl Q) E
(packet_loss_data t mid (f_equal(@memory_globals _)Eq) Bad)).
intros a I;inversion I.
- destruct(checked_throw op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre & en & mid & Prefix & Data & R & Q & E & F)].
+ exact(Reject t _ Early eq_refl (rejection_tail_same t ev)).
+ pose proof(proj1(Stack pre en None Prefix Logic.I Data))as(A & Cur & Empty & _).
exact(Reject pre None Prefix Logic.I (throw_generic_tail h pre en mid t f ev exn Mh Prefix Data R A Empty (Ga en mid _ R E) E F)).
Qed.
End Qz2859.

Module Qz285a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz20fd Qz2255 Qz253a Qz1d6e Qz1f41 Qzd62 Qzd57 Qz162.
Open Scope N_scope.

Lemma fresh_storage {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fresh_step x y ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After (hp & stop & Frame & Keys & Hi) (ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof Cache as(_ & _ & _ & top & _ & _ & _ & (Ht & _ & _ & BT & TF & FM & MF & FH & _) & _).
unfold heap_ptr_at in H,Ht;rewrite H in Ht;injection Ht as <-.
apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
intros q _ Bound;apply Keep;lia.
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
exact(cache_prefix_heap_only x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp stop Cache H Ptr Al Bounds Keys D B Keep).
- refine(rows_heap_step x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Frame _ Before After).
intros k [<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
End Qz285a.

Module Qz285b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz225a Qz2322 Qz232f Qz25ed Qz1f41 Qz21ae Qzd62 Qz3 Qz1569 Qz13ce Qz436 Qz22 Qzd57 Qz11da Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz1a2.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\
(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
split;[exact(record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run Key)|].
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
intro L.
exact(setup_lookup_storage address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After (executing_stack_data x en ev rec eq_refl St) RM C Idx Order Addr Mode Run
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End Qz285b.

Module Qz285c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qzed7 Qz464 Qz1be Qz21c4 Qz21c5 Qz25b2 Qz1d6f Qz2322 Qz2317 Qz21c7 Qz223a Qz1bbd Qzdb Qz3 Qzfc9 Qz2da Qzd91 Qz46 Qze5 Qz4c Qz2bf Qzd8a Qz113c Qz1bed Qz45f Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz16b7 Qz31f Qz461 Qz51 Qz843 Qz484 Qz255 Qz96b Qz5 Qz1a2 Qz5f Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Lemma fits_store (x z:state 64 F) dst val r:
slot_write[72;184]dst val=true ->active_child x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->parent_push_fits x ev ->parent_push_fits z ev.
Proof.
intros Sq Ev Run Flow Fits.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr v Sq Ev A V)as(i & wv & In & -> & ->).

apply(fits_fields x z ev Fits);intros j J;unfold gas_cell;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.

Local Abbreviation Entry:=(fun x=>Live x /\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x /\parent_push_fits x ev).

Lemma entry_transfer:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

intros x z E D B (Base & W);split;[exact(T x z E D B Base)|].
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact(W i I).
Qed.

Theorem checked_room_suffix (e:state 64 F) stmt bnd extra special suffix:
checked_extra_effects special(effect_function bnd 5)suffix=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
preserves_phrase stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B (Base & Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(fits_fields x z ev Fits);intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }
refine(checked_extra_effects_sound _ e Inv T0 _(checked_function_invocation _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as((Ix & W) & Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:stack_effect f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(saved_writer_cell _ e ev rec (rec+n2w i)%w _ M Fr Gap (or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At (conj Sx(W i I)) Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
2:{ subst f;apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
apply(charge_gas_keeps_cell x z args p ls rt r0 ev (proj1 Mx) Ev Enter Body Fl);
intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
split;[split|apply Step;rewrite Chg;reflexivity].
* exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M (or_introl Chg) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T0 x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
2:{ subst f;exact(pop_keeps_room x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
split;[split|apply Step;rewrite Pop;reflexivity].
* exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M (or_intror Pop) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros i I;rewrite <- (W i I);unfold gas_cell.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;pose proof(record_low ev rec Gap i I);lia. }
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(setup_mask o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa & Pln).
exact(conj Wa(Move x z Pln Px)).
+ exact(Writers site f args Boundary (or_introl Wr) Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(launch_store q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as((Ix & W0) & Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ exact(fits_store x z _ _ r0 Sp (proj1(proj1(proj1(proj2(proj1(proj1 Ix)))))) Body Fl Fits). }
split.
2:{ intros i I;rewrite <- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp (proj1(proj1(proj1(proj2(proj1(proj1 Ix)))))) Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(light_launch_store_keep x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem checked_room_setup (e y:state 64 F) stmt bnd extra special:
(exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix /\

checked_extra_effects special(effect_function bnd 5)suffix=true) ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros (key & sh & es & tail & -> & Check) Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in *.
pose proof(proj1(proj2(proj1(proj1(proj1 Seed)))))as St.
refine(start_with_pop e y key sh es tail ev rec Entry M Fr St entry_transfer _
(checked_room_suffix e stmt bnd extra special tail Check Class M Writers Special) Seed Run).
assert(Here:calls_here stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At (Ix & W) Enter Body Fl.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
split;[split|].
- exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt (strlit "stack_pop") es M (or_intror eq_refl) Here x p ls rt r z At (proj1 Ix) Enter Body Fl).
- exact(proj2(buffer_arenas_stack_invocation stmt e ev rec M Fr stmt (strlit "stack_pop") es ltac:(auto) Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(saved_writer_cell stmt e ev rec (rec+n2w i)%w _ M Fr Gap (or_introl(ex_intro _ i(conj I eq_refl)))
stmt (strlit "stack_pop") es eq_refl Here x p ls rt r z At (conj Sx(W i I)) Enter Body Fl)).
Qed.

Theorem quiet_room_setup (e y:state 64 F) f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e Inv site f args) ->
Entry e ->evaluate(started_prefix(function_body f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(checked_room_setup e y _ launch_bnd (fun _=>false) launch_store _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _ [W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End Qz285c.

Module Qz285d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz25b2 Qz225a Qz1918 Qzdb Qz3 Qz1569 Qz13d6 Qz13ce Qzf95 Qz436 Qz46 Qze5 Qz113c Qz22 Qz1bb9 Qz45b Qz11da Qz17 Qzdfe Qz11d3 Qz1c0b Qz2ff Qz60f Qz31f Qz7e Qz255 Qz96b Qz1a3 Qz5 Qz1d2e Qz1d Qz1a2 Qz5f.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fits_scratch (x z:S) ev:
frame_record ev ->parent_push_fits x ev ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->parent_push_fits z ev.
Proof.
intros (L & H & _) Fit K.
change(scratchStart<=w2n ev)in L;change scratchEnd with 2965299200 in H.
apply(fits_fields x z ev Fit);intros i I;unfold gas_cell;apply K.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma fits_extend (start x z:S) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
parent_push_fits x ev ->parent_push_fits z ev.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).

intros Fits;apply(fits_fields x z ev Fits);intros i I;unfold gas_cell;apply Hz.
all: pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
try (intro Eq;apply(f_equal w2n)in Eq);
rewrite ?frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma fits_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->frame_record ev ->parent_push_fits x ev ->parent_push_fits z ev.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run (target & Addr & Mode).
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
destruct(proj1(proj2 St))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(executing_stack_floor x ev rec St)as Low.
intros (_ & H & _) Fits;apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.
End Qz285d.

Module Qz285e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz223f Qz2240 Qz224f Qz25f5 Qz1f41 Qz1918 Qzd62 Qz3 Qzf95 Qze5 Qz113c Qz1bb9 Qzd57 Qz45b Qz1bed Qz1f2a Qzf42 Qz17 Qz1c0b Qz31f Qz7e Qz5 Qz1d Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Section Writers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Layout:=(fun x:S=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma expand_storage (x t:S) ev rec addr site args p ls rt r:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec addr ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev ->
cellP x ev rec addr(memory x addr) ->Layout x ->Layout t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Cell LayoutX.
assert(Seed:setup_live x bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x).
{ split;[split;[intros owns T;exists owns;auto|exact Cell]|split;auto]. }
destruct(setup_expand start x t x ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r
Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Seed)as(_ & _ & Data).
apply(setup_storage start x t bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
pose proof(proj1 Cell)as Sx.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
pose proof LayoutX as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _) & _).
intros ws _ _ q _ Bound;apply Low;change(w2n hp<=scratchStart)in Max;lia.
Qed.

Lemma warm_storage (x z:S) ev rec a args p ls rt r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
placed_frame_buffer x ev ->guest_arenas x ->cellP x ev rec a(memory x a) ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->Layout x ->Layout z.
Proof.
intros M Fr Gap Clear Before After Root Bf Ga Cell Enter Body Fl Key LayoutX.
assert(Seed:setup_context x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(setup_warm_call x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as((_ & Data & _) & _).
apply(setup_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
destruct Key as(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
intros ws Low Top.
exact(setup_warm_band en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws
M (proj1(proj1(proj1 Cell))) Fr (root_driver_memory_frame x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root) Arg Body Low Top).
Qed.
End Writers.
End Qz285e.

Module Qz285f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz25b2 Qz285a Qz2241 Qz2316 Qz21c8 Qz225a Qz232e Qz21c1 Qz2251 Qz236d Qz2255 Qz238d Qz285b Qz2322 Qz232f Qz25f2 Qz21c6 Qz285c Qz285d Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qz224e Qzd62 Qzdb Qz3 Qz1569 Qzf91 Qzf8d Qz13ce Qz436 Qze5 Qz2bf Qz113c Qz22 Qzd57 Qz1bed Qz1f24 Qzf1e Qzf42 Qz17 Qzdfe Qz944 Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz255 Qz96b Qz1a3 Qz5 Qz1d Qz9ec Qzf70 Qz1a2 Qz2077 Qz2075 Qz5f Qz64.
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

Lemma quiet_storage_room start h pre f0 ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Qz1d.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z) /\(parent_push_fits x ev ->parent_push_fits z ev)) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\parent_push_fits pre ev.
Proof.
intros Kind Hit H Run Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price Layout Lookup Seed.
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:(((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec) /\parent_push_fits pre ev).
{ destruct Result as((((W & _ & R) & Bg) & _) & Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(quiet_room_setup s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here x p ls rt v z Visit ((((WaX & Lx0 & Other) & BgX) & Rx) & Fit) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->parent_push_fits z ev ->
(((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec) /\parent_push_fits z ev).
{ intros ((W & T) & Bg) R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(fits_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Fit). }
3:{ exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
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
Live ev rec a y ->Qz7e.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z') /\(parent_push_fits y ev ->parent_push_fits z' ev)).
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
4:{ exact(fits_scratch x z ev Fr Fit High). }
3:{ exact(warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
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
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z /\parent_push_fits z ev).
{ destruct Z as(L & R & Lay & Room);exact(Join L R Lay Room). }
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\Layout y /\parent_push_fits y ev) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru & Su & Room);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|apply(fits_fields u y ev Room);intros;unfold gas_cell;now rewrite(f_equal fst E:memory y=memory u)].
refine(refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su & Room);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_ & _ & _ & _ & Hi);exact(fits_scratch u y ev Fr Room Hi)]].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass & KeepFit).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(conj(Pass (storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass & KeepFit).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Lemma quiet_room_prefix input ctxt s0 k sys lower h pre f0 ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec (ev+n2w 112)%w pre /\parent_push_fits pre ev.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init (proj1 Seed))as Pricing.
refine(quiet_storage_room start h pre f0 ev rec kb Kind (reached_trans _ _ _ _ _ _ Sys Hit) H Exec
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
intros St0 Handles Here Visit Enter Run Key.
destruct(record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap St0 Handles Here Visit Enter Run Key)as(R & L).
refine(conj R(conj L _)).
exact(fits_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap St0 Handles Here Visit Enter Run Key Fr).
Qed.
End Loss.
End Qz285f.

Module Qz2860.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1cba Qz239d Qz239c Qz238c Qz2851 Qz20b7 Qz2372 Qz2388 Qz2063 Qz225a Qz2256 Qz2374 Qz2852 Qz2604 Qz238d Qz238e Qz2853 Qz2438 Qz2322 Qz232f Qz2248 Qz2397 Qz230d Qz2854 Qz224f Qz1f41 Qz21ae Qz25e3 Qz25bf Qz2855 Qz2387 Qz2398 Qz1f55 Qzd62 Qzdb Qz3 Qz13ce Qz436 Qz1bf Qz1c5 Qzdf8 Qz2e3 Qzd8a Qz473 Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz13a3 Qz2ff Qz1c3f Qz60f Qzf54 Qz7e Qz50 Qz51 Qz255 Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz5f.
Import Qz2859 Qz284f Qz21b6 Qz946.
Import Qz284a.
Import Qz284d.
Import Qz285f Qz2430 Qz1175.
Open Scope N_scope.

Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma quiet_order_fields input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
forall d op h t ret ev cont,
reached frame_iteration (dec_clock x) frame_dispatch_call d ->state_frame d=state_frame x ->
(op=244 \/op=250) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame d ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->
evaluate(function_body(opcode_decl op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->
caller_placement t ev cont /\frozen_launch d t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old
d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:state_frame h=state_frame(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(storage_layout_frame start x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(active_child x ev)in Ev;unfold active_child in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold active_child in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(initialized_dispatch_key_order input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(active_child x ev)in Ev;unfold active_child in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as <-.
change(caller_placement t ev rec /\frozen_launch (state_frame d)t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t));rewrite Frame.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.

assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(frozen_quiet input ctxt s0 k lower (dec_clock x) h t (opcode_decl op) ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P
(reached_trans _ _ _ _ _ _ Sys Hit) Lt Kind Nest Xs Hp Hi _ _ Run Flow0).
2:{ intros pre Exec.
exact(proj2(Qz285f.quiet_room_prefix (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre (opcode_decl op) ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec
Before After Buf Arena Mx Fr Gap (proj1 Xs) LayoutTick (ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj TxOrder (proj1(proj2 Old)))))). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(lookup_failure_impossible input ctxt s0 k sys (dec_clock x) d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(reduce_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(reduce_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(quiet_setup_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick
(ex_intro _ aa(ex_intro _ ak Linked)) h (opcode_decl op) pre r _ eq_refl
(reached_trans _ _ _ _ _ _ Site LocalHit) LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }

Qed.
End Setup.
End Qz2860.

Module Qz2861.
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

Import Qz2739 Qz2098 Qz20b5 Qz273d Qz2733 Qz2738 Qz276e Qz2737 Qz1979 Qz21b3 Qz20fe Qz2097 Qz21c1 Qz1a55 Qz27ad Qz27ce Qz1f41 Qz1f55 Qzd62 Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf42 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz2ff Qz60f Qz10 Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz190e Qz1d Qzc Qz9ec Qz5f.
Import Qz27f2 Qz27f3 Qz2435 Qz21ae Qz23f7 Qz27c2 Qz235d Qz27f1 Qz277d Qz473 Qz2063.
Import Qz13ce Qz113c Qzfad Qz90.
Import Qz27f4 Qz284f Qz21b6 Qz2831 Qz2830 Qz22f6 Qz2e3 Qz13a3 Qz1b10 Qz162 Qz1b90 Qz1b19 Qz13d6 Qz1c3f.
Import Qz2850 Qz2860.
Import Qz284a.
Import Qz284d.
Import Qz2430.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem ordered_after_quiet lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->metered_head x ->ordered_head x ->
record_launch (dec_clock x) y ->
(forall en (b:word 8) h z r ev rec tail,
(exists pc,en=frame_call_state(before_selection(dec_clock x))pc) ->
reached frame_iteration (dec_clock x) frame_dispatch_call en ->state_frame en=state_frame x ->
List.In(w2n b)[240;241;242;245] ->
current_chain x ev rec tail ->placed_frame_buffer x ev ->
reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
caller_placement z ev rec /\frozen_launch en z ev /\(~active_child z ev ->~packet_loss_shape z /\published_mark z)) ->
launch_history x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(ordered_activation_dispatch start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Pr))as Visit.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(quiet_order_fields bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia) KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) (readable_same bs tx msg fence first x (dec_clock x) eq_refl Read)
en (w2n b) h z r ev rec Site Frame Quiet Hit H (proj1 C) (proj1(proj2 C)) Body Flow).
Qed.
End Cleanup.
End Qz2861.

Module Qz2862.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2322 Qz232f Qz25ed Qz1f41 Qz21ae Qzd62 Qz3 Qz1569 Qz13ce Qz436 Qz22 Qzd57 Qz11da Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz1a2.
Import Qz2375 Qz225a Qze5 Qz1ca3 Qz248.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\
(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key.
split;[exact(proj1(funds_record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run Key))|].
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
intro L.
exact(setup_lookup_storage address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After (executing_stack_data x en ev rec eq_refl St) RM C Idx Order Addr Mode Run
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End Qz2862.

Module Qz2863.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2365 Qz21c5 Qz2366 Qz236b Qz225b Qz225a Qz232e Qz21c1 Qz2432 Qz243f Qz242d Qz2322 Qz234b Qz2257 Qz224f Qz1f41 Qzd62 Qz1ca3 Qzdb Qz3 Qz1 Qz1569 Qz436 Qz46 Qze5 Qz248 Qzd8a Qz473 Qz22 Qzd57 Qz1192 Qz1bed Qzf42 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1a2 Qz5f Qz4b.
Import Qz2440 Qz25d9 Qz22b1 Qz25fe Qz20fd Qz21b1 Qz25d4 Qz1cc4 Qz9ff Qz1ebf Qz2157 Qz1cb5 Qz1f1f Qz12f9.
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


Theorem paid_account_storage input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX.
pose proof(proj1(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender))as((_ & ((Rz & Cz) & _) & _) & _).
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof LiveX as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique x ws item w q (proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
enough(Band:setter_band x z ws bs)by(intros q0 Lo Hi;apply Band;lia).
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
exact(get_account_band input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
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
exact(alive_band ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout (proj1 Ix) Addr KeyArg Low End Work Run).
Qed.
End Loss.
End Qz2863.

Module Qz2864.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz25b2 Qz223b Qz2322 Qz285c Qz2258 Qz2257 Qz21c7 Qz1ca3 Qzdb Qz3 Qz2da Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1ca7 Qz1ca5 Qz17 Qz971 Qz2ff Qz48b Qz31f Qz461 Qz96b Qz5 Qz1a2 Qz5f Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Local Abbreviation Entry:=(fun x=>Live x /\record_words o x rec).

Local Abbreviation Inv:=(fun x=>Entry x /\parent_push_fits x ev).

Theorem paid_room_setup (e y:state 64 F) f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
preserves_invocation(before_mark funds_mark(function_body f0))e Inv site f args) ->
Entry e ->evaluate(before_mark funds_mark(function_body f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(checked_room_setup o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ no_getter extra sender_special _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;unfold no_getter in B;apply andb_true_iff in B as[B Ne].
unfold call_bnd,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args _ [Wr|Ext] Here.
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At ((Ix & W) & Fits) En Body Flow.
split;[split|].
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
all:(
pose proof(path_mapped _ _ _ _ M At)as Mx;
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev;
destruct En as(vs & _ & Look & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.charge_lookup Look)as ->;
destruct state_charge_writes_checked as(A & K & Fw);
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r0 (proj1 Mx) Ev A K Fw charge_cw Body)as Keep).
2:{ apply(fits_fields x z ev Fits);intros i I;unfold gas_cell;apply Keep;intros j J Eq.
apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia. }
intros i I;rewrite <-(W i I);unfold gas_cell;apply Keep;intros j J Eq.
pose proof(record_low ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Qz2864.

Module Qz2865.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz25b2 Qz285a Qz2252 Qz2862 Qz2316 Qz2863 Qz21c8 Qz225a Qz232e Qz2864 Qz2375 Qz21c1 Qz2251 Qz236d Qz2255 Qz2440 Qz242d Qz2322 Qz232f Qz25f2 Qz21c6 Qz25a0 Qz285d Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qzd62 Qz1ca3 Qzdb Qz3 Qz1569 Qzf91 Qzf8d Qz13d6 Qz13ce Qz436 Qz46 Qze5 Qz2bf Qz248 Qzd8a Qz473 Qz113c Qz22 Qzd57 Qz1bed Qz1f24 Qzf1e Qzf42 Qz11da Qz17 Qzdfe Qz944 Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz96b Qz1a3 Qz5 Qz1d2e Qz1d Qz9ec Qzf70 Qz1a2 Qz2075 Qz5f Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma funds_fits_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->frame_record ev ->parent_push_fits x ev ->parent_push_fits z ev.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run (target & Addr & Mode).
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
destruct(proj1(proj2 St))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(executing_stack_floor x ev rec St)as Low.
intros (_ & H & _) Fits;apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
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

Lemma paid_room_prefix input ctxt s0 k sys lower h pre op ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec (ev+n2w 112)%w pre /\parent_push_fits pre ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.

pose proof(fun site args x p ls rt v z=>funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:(((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec) /\parent_push_fits pre ev).
{ destruct Result as((((W & _ & R) & Bg) & _) & Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(paid_room_setup s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here Sender x p ls rt v z Visit ((((WaX & Lx0 & Other) & BgX) & Rx) & Fit) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->parent_push_fits z ev ->
(((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec) /\parent_push_fits z ev).
{ intros ((W & T) & Bg) R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(fits_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Fit). }
3:{ exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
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
Live ev rec a y ->Qz7e.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z') /\(parent_push_fits y ev ->parent_push_fits z' ev)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
destruct(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key)as(R & L).
refine(conj R(conj L _)).
exact(funds_fits_lookup input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Gap St Ix Here' Path Enter' Body' Key Fr). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(record_trans s x z rec Rx W)| |].
2:{ apply(fits_fields x z ev Fit);intros off Bound.
exact(proj2(proj2(paid_account_slot off ltac:(lia) s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender))). }
exact(paid_account_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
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
4:{ exact(fits_scratch x z ev Fr Fit High). }
3:{ exact(warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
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
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z /\parent_push_fits z ev).
{ destruct Z as(L & R & Lay & Room);exact(Join L R Lay Room). }
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y /\parent_push_fits y ev) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Su & Room);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|apply(fits_fields u y ev Room);intros;unfold gas_cell;now rewrite(f_equal fst E:memory y=memory u)].
refine(refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su & Room);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_ & _ & _ & _ & Hi);exact(fits_scratch u y ev Fr Room Hi)]].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass & KeepFit).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(conj(Pass (storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass & KeepFit).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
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
End Qz2865.

Module Qz2866.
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
Import Qz239b Qz238b Qz243b Qz243e Qz243d Qz239a Qzdb Qz3 Qz2b0 Qz2a5 Qz13ce Qzd91 Qz150 Qz46 Qz2b2 Qze5 Qz13af Qzdf8 Qzd8a Qz4aa Qz17 Qz946 Qzdc8 Qz2b4 Qz504 Qzef7 Qz2ff Qz60f Qz2e4 Qz7e Qz50 Qz51 Qz4b7 Qzeba Qz1a3 Qz5 Qz1d Qz1c4b Qz96d Qz162 Qz5f.
Import Qz284a Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_upper_mark input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_launch_rows s ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
published_mark t /\~active_child t ev /\forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:separated_records ev rec [])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(saved_transfer_launch s t ev rec [] empty (proj1 Ms) Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
destruct(output_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:continuation_word en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(resume_output_marks begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell site msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }

assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite (Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i & I & ->);rewrite frame_slot_offset in H by lia;lia. }
pose proof(opening_keeps_registered en opened entry s msg (proj1 Me) Gen Gentry _ Open)as Registered.
assert(Q:readable_start_mode entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(missing_readable_launch_rows s entry site msg hp _ _ (fun i I=>Fields i ltac:(lia)) Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold heap_ptr_at;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _ (or_intror(or_introl eq_refl))).
-- exact(Registered _ (or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(opened_child_handle_layout en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by lia;lia. }
destruct(frame_open_operand_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open)
as(ch & cr0 & base0 & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr msg out D U Pairs (N.le_trans _ _ _ Time Cl)
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive & CurF & Watch & _).
split.
{ refine(publish_mark entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold has_word;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold gas_cell;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold active_child in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as <-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite (Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite frame_slot_offset in H by lia;lia.
Qed.

Lemma paid_upper input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_launch_rows s ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
exact(proj2(proj2(paid_upper_mark input ctxt s0 k lower s t ev rec D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run))).
Qed.
End Qz2866.

Module Qz2867.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22b1 Qz2425 Qz21be Qz243b Qz242d Qz2222 Qzdb Qz3 Qz1247 Qz12c7 Qz1bf Qzd8a Qz1176 Qz946 Qz90 Qz60f Qz2ee Qz1ec9 Qz19d Qz7e Qz1a3 Qz5 Qz1d Qz96d.
Import Qz21bd.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.


Theorem readable_push_safe input ctxt s0 k lower s u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start begin_generic s ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),u) ->lower<=clock u ->
readable_launch_rows s ->~busy_launch s.
Proof.
intros D start U P Site Run Time Rows (en & msg & Context0).
pose proof Context0 as(entry & child & cr & a & final & out & Path & Ret & Local & Frame & Act & Cur & Fr & Lo & Gap & Full & At & Busy & Own & High & Order & Miss & (hp & Heap) & Jr & site & Here & Cm & Args & Cells).
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Nested.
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
assert(E:body=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(reached_trans _ _ _ _ _ _ Move Hit)as Read.
exact(returning_prologue_witness_separate input ctxt s0 k en w y rv a lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Whole Exit)) Pro Read High Order Exit).
Qed.
End Qz2867.

Module Qz2868.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz2244 Qz223e Qz1c3b Qz1c39 Qz2245 Qz21b6 Qz223d Qz21bd Qz3 Qz1 Qz1bf Qze5 Qzd8a Qz473 Qz2f0 Qz191 Qz17 Qz946 Qz971 Qz90 Qz2ff Qz60f Qz10 Qzf54 Qz1ca0 Qz7e Qz50 Qz51 Qz255 Qz1919 Qz1a3 Qz5 Qz1d Qzc Qz96d Qzf68.
Import Qz284a.
Import Qz2858 Qz284d.
Import Qz96b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2857 Qz284f Qz2853 Qz2248 Qz223c Qz13ce Qz13a3 Qz162 Qz1b19 Qz23d3 Qz22 Qz46 Qz5f Qz1bed Qz1b00.

Import Qz23ca Qz1f44 Qz2866 Qz2867 Qz2538.
Import Qz243b.
Import Qz1ca3.
Import Qz248.
Import Qz191.
Import Qz23c8.
Lemma frozen_paid input ctxt s0 k lower (s h t:S) f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body f)h ->lower<=clock t ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(before_mark funds_mark(function_body f),h)=(rr,pre) ->launch_flow rr ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall target u en,caller_path funds_mark target u (function_body f) h ->
reached(function_body f)h begin_generic en ->memory_globals en=memory_globals u ->
paid_addresses u en ->readable_launch_rows en) ->
(forall pre,evaluate(before_mark funds_mark(function_body f),h)=(None,pre) ->parent_push_fits pre ev) ->
evaluate(function_body f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
caller_placement t ev rec /\frozen_launch s t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready Rows RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Stack:forall pre (en:S) rr,evaluate(before_mark funds_mark(function_body f),h)=(rr,pre) ->launch_flow rr ->
memory_globals pre=memory_globals en ->executing_stack_state en ev rec).
{ intros pre en rr Pre L Data.
apply(executing_stack_data pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qz1b00.owned_packet_cell s ev(ev+n2w 88)%w)as Own.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_ & Hand & _).
destruct(reject_watch_seed s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark funds_mark(function_body f),h)=(rr,pre) ->launch_flow rr ->
rejection_tail pre t ev ->caller_placement t ev rec /\frozen_launch s t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t)).
{ intros pre rr Pre L Tail.
destruct(frozen_rejection s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre rr Pre L) Tail)as(K & E).
split;[exact(rejected_placement s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre rr Pre L) Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(function_body f)h begin_generic en ->
evaluate(begin_generic,en)=(rr,mid) ->guest_arenas en).
{ intros en mid rr R Eval.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Hit R) ltac:(lia)). }
destruct(funds_run h t f r ev (fun _=>True) Kind Flow HRun (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ exact(Reject t _ Early eq_refl (rejection_tail_same t ev)). }
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(function_body f)h begin_generic en ->guest_arenas en).
{ intros en Here;destruct(evaluate(begin_generic,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(funds_success f h t r ev Kind Mh Flow Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & (target0 & Path0) & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
split.
- refine(published_placement s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre None Run Logic.I) (Stack pre pre None Run Logic.I eq_refl) (RoomFit pre Run) _ _).
{ unfold active_child;rewrite(f_equal globals Back:globals t=globals mid);exact(proj1(proj2(paid_upper_mark input ctxt s0 k lower en mid ev rec D Root (path_mapped _ _ _ _ Mh Reach) Arena Fr Gap St Live U P Le Call))). }
intros q Low Away;rewrite(f_equal (@memory 64 _) Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(paid_upper input ctxt s0 k lower en mid ev rec D Root (path_mapped _ _ _ _ Mh Reach) Arena Fr Gap St Live U P Le Call q Low Away).
- split.
+ refine(frozen_publication s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre None Run Logic.I) _).
intros q Low Away;rewrite(f_equal (@memory 64 _) Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(paid_upper input ctxt s0 k lower en mid ev rec D Root (path_mapped _ _ _ _ Mh Reach) Arena Fr Gap St Live U P Le Call q Low Away).
+ intros _;split;[|exact(published_data mid t (f_equal (@memory_globals _) Back) (proj1(paid_upper_mark input ctxt s0 k lower en mid ev rec D Root (path_mapped _ _ _ _ Mh Reach) Arena Fr Gap St Live U P Le Call)))];intro Bad.
pose proof Arena as(hp0 & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof(proj1(proj2 St))as(base & cap & top & _ & _ & T & Bound & _).
rewrite Sp in T;injection T as <-.
refine(push_no_loss_without_transfer input ctxt s0 k en mid ev rec [] D Root Act Arena
(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp (conj Fit Bound))))) (conj Fr(conj Gap _))
(or_intror(readable_push_safe input ctxt s0 k lower en mid D U P Root Call Le Live)) Call
(packet_loss_data t mid(f_equal (@memory_globals _) Back) Bad)).
intros a I;inversion I.
Qed.
End Qz2868.

Module Qz2869.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz23a7 Qz2063 Qz23a5 Qz225a Qz232e Qz21c1 Qz23a4 Qz2430 Qz2441 Qz2438 Qz243f Qz2248 Qz2397 Qz1f41 Qz21ae Qz25e3 Qz25bf Qz2855 Qz2398 Qz1f55 Qzd62 Qz1ca3 Qzdb Qz3 Qz436 Qz1bf Qz1c5 Qz248 Qzd8a Qz473 Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec Qz1175 Qz5f.
Import Qz284a.
Import Qz284d.
Import Qz2865.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2868 Qz284f Qz21b6 Qz27cd Qz946.
Lemma paid_order_fields input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
forall d op h t ret ev cont,
reached frame_iteration (dec_clock x) frame_dispatch_call d ->state_frame d=state_frame x ->
(op=241 \/op=242) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame d ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->
evaluate(function_body(opcode_decl op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->
caller_placement t ev cont /\frozen_launch d t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old
d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:state_frame h=state_frame(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(storage_layout_frame start x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(active_child x ev)in Ev;unfold active_child in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold active_child in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(initialized_dispatch_key_order input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(paid_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qzf42.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder (proj1(proj2 Old))):
paid_tables bs pl rows n bo arr tx log buf msg fence first (dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(active=ev)by(change(active_child x ev)in Ev;unfold active_child in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as <-.
change(caller_placement t ev rec /\frozen_launch (state_frame d)t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t));rewrite Frame.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.

assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(frozen_paid input ctxt s0 k lower (dec_clock x) h t (opcode_decl op) ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P
(reached_trans _ _ _ _ _ _ Sys Hit) Lt Kind Nest Xs Hp Hi _ _ _ Run Flow0).
3:{ intros pre Exec. exact(proj2(Qz2865.paid_room_prefix (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec Before After
Buf Arena Fr Gap (proj1 Xs) LayoutTick Init Safe Seed Target)). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(no_paid_alive (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(readable_sender (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(paid_accounts_only (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(reduce_paid_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
intros target u en Path Reach Data Args.
exact(value_rows (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en
D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap (proj1 Xs) LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
End Qz2869.

Module Qz286a.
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

Import Qz2739 Qz2098 Qz20b5 Qz273d Qz2733 Qz2738 Qz276e Qz2737 Qz1979 Qz21b3 Qz20fe Qz2097 Qz21c1 Qz1a55 Qz27ad Qz27ce Qz2430 Qz1f41 Qz1f55 Qzd62 Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf42 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz2ff Qz60f Qz10 Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz190e Qz1d Qzc Qz9ec Qz5f.
Import Qz27f2 Qz27f3 Qz2435 Qz21ae Qz23f7 Qz27c2 Qz235d Qz27f1 Qz277d Qz473 Qz2063.
Import Qz13ce Qz113c Qzfad Qz90.
Import Qz27f4 Qz284f Qz21b6 Qz2831 Qz2830 Qz22f6 Qz2e3 Qz13a3 Qz1b10 Qz162 Qz1b90 Qz1b19 Qz13d6 Qz1c3f.
Import Qz2861 Qz2869.
Import Qz284a.
Import Qz284d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem ordered_after_calls lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->metered_head x ->ordered_head x ->
record_launch (dec_clock x) y ->
(forall en (b:word 8) h z r ev rec tail,
(exists pc,en=frame_call_state(before_selection(dec_clock x))pc) ->
reached frame_iteration (dec_clock x) frame_dispatch_call en ->state_frame en=state_frame x ->
List.In(w2n b)[240;245] ->
current_chain x ev rec tail ->placed_frame_buffer x ev ->
reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
caller_placement z ev rec /\frozen_launch en z ev /\(~active_child z ev ->~packet_loss_shape z /\published_mark z)) ->
launch_history x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(ordered_after_quiet start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Pr))as Visit.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(paid_order_fields bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia) KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) (readable_same bs tx msg fence first x (dec_clock x) eq_refl Read)
en (w2n b) h z r ev rec Site Frame Value Hit H (proj1 C) (proj1(proj2 C)) Body Flow).
Qed.
End Cleanup.
End Qz286a.

Module Qz286b.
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
Import Qzf61 Qz235d Qz22b1 Qz25b0 Qz23fa Qz25b4 Qz25b1 Qz25b3 Qz2564 Qz240c Qz2414 Qz25b5 Qz2437 Qz242d Qz2322 Qz1f41 Qz21ae Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz1cb1 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qzf5b Qz7e Qz50 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1181 Qz1d Qz9ec Qz1c8.
Import Qz96b Qz2324.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem parked_open input ctxt initial k sys d (s h t:S) second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(creation_body second)h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->mapped h ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
exists a z last ev rec ca sender sp m v,
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
state_frame t=state_frame last /\mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
executing_stack_state s ev rec /\executing_stack_state a ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->parent_push_fits pre ev) ->parent_push_fits a ev) /\
record_words s a rec /\above_active_frame s a ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb /\
packet_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss (x & Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(packet_kind_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r
D Site Via Order Before After High M Loss)as(a & ev & rec & ca & sender & sp & fp & m & en & fin & o &
Back & Result & At & Next & Flow & Run & Cm & Kind & Ca & Mark & _ & Off & Size & Scalars & Low & Bound & Room & _ &
Gl & From & Cell & _ & _ & Outside & Fr & Gap & Stack & T & Sender & K & Sp & Fp & Orig & FitA & Saved & Above & Watch & Step).
destruct Result as[(rv & w & Value & Ret)|(ex & Err & Same)];[|congruence].
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(creation_trace_run en fin m ca o (proj1 Me) Cm Kind Cell Flow Run)
as(z & last & Loc & Trace & Guard & Rest & Exit).
destruct(creation_depth en z last m o (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm Flow Rest)
as[(fault & Fail & _)|(v & depth & Done & _ & _ & Open & Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Site Path U P Time Floor (storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Order Before After Me Te K Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
pose proof(reached_trans _ _ _ _ _ _ Path (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I H;unfold has_word;rewrite(proj2 Loc)by auto;exact H. }
exists a,z,last,ev,rec,ca,sender,sp,m,v.
refine(conj Start(conj Eval(conj(eq_trans Back Exit)(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _)))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Ca]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
split;[exact Orig|split;[exact Stack|split;[exact FitA|]]].
refine((conj Saved(conj Above(conj(conj Watch Step)_)))).
exact(guard_rows input ctxt initial k sys d s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After
Next Gl Low (fun q H=>Outside q(or_introl H)) Trace eq_refl Step).
Qed.
End Qz286b.

Module Qz286c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz25b0 Qz2851 Qz223c Qz223e Qz1b19 Qz46 Qz13a3 Qz1b00 Qz5 Qz162.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma pushed_headers (s a t:S) ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb ->
(forall q,w2n rec<=w2n q ->memory t q=memory a q) ->~packet_header_change s t ev.
Proof.
intros Nest X Hp Hi (Watch & _) Upper.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Keep:forall q,owned_packet_cell s ev q ->scratchStart<=w2n q ->memory t q=memory s q).
{ intros q Own Floor.
destruct(reject_watch_seed s root stack ev rec tail l hp q Nest X Hp Hi Own Floor)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi q Own Floor)as(_ & Hand & _ & Low & _).
rewrite Upper by exact Low.
exact(proj2(proj2(proj2(Watch q Cls Away Hand Cell)))). }
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) &
(v & d & n0 & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply frame_slot_offset;lia).
intros[Log|[Del|[(u & i & U & I & Lost)|(x & i & V & I & Lost)]]].
- apply Log;apply Keep;[left;exists tab;split;[exact Name|now left]|].
rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Del;apply Keep;[left;exists tab;split;[exact Name|right;now left]|].
rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Name in U;injection U as <-.
assert(Sm:i<88)by(cbn in I;intuition lia).
apply Lost;apply Keep;[left;exists tab;split;[exact Name|right;right;left]|];
rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Slot in V;injection V as <-.
apply Lost;apply Keep;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz286c.

Module Qz286d.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf61 Qz25b0 Qz286c Qz2851 Qz21b1 Qz21b3 Qz2852 Qz2616 Qz242f Qz2322 Qz230e Qz25d4 Qz1f41 Qz25bf Qz13cd Qz13ce Qz150 Qz46 Qz2e3 Qzd8a Qz13a3 Qz1c99 Qz2cd Qz2db Qz1b08.
Import Qz12f9 Qz1cba Qz2564.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_pushed_clear (start s a z t:S) ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb:
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
suspended_clear s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
executing_stack_state s ev rec ->
record_words s a rec ->above_active_frame s a ev ->
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb ->
(forall q,w2n rec<=w2n q ->memory t q=memory a q) ->
active_child t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
frame_link t cr ev rec (n2w 2) m ->
packet_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(forall ws item,live_cache s ws item ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->w2n ws+40<=w2n bs ->setter_band z t ws bs) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->suspended_clear t msg.
Proof.
intros FullHead Read Clear Layout ((A & C & _) & _)
Keep Above Packet Upper Et Ct Link LayoutZ Band World Good
r p (e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge) Loss.
pose proof FullHead as(((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain).
pose proof Layout as(ws & item & labels & Work & PL & Placed & Loc & Prefix & Sep & Rows).
unfold active_child in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:current_chain s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ N)))as Trans.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(AboveAll:above_active_frame s t ev).
{ intros q I;rewrite Upper by lia;exact(Above q I). }
assert(V:spill_chain t child cr ((child,cr)::(ev,rec)::tail)).
{ refine(spill_child _ _ _ ev rec (n2w 2) m _ ltac:(discriminate) Link _).
apply Trans;intros q ([(i & Small & ->)|Hi] & Away).
- rewrite Upper by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
exact(Keep i ltac:(lia)).
- exact(AboveAll q Hi). }
pose proof(chain_determined t child cr _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((l & X) & _).
pose proof X as(_ & (_ & Tf & _) & _).
pose proof(proj1 Prefix)as(hp & Hp & _ & Limit & _).
assert(Stable:~packet_header_change s t ev).
{ exact(pushed_headers s a t ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb N X Hp Limit Packet Upper). }
destruct(launch_damage_needed start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p
World Layout FullHead Read Good Clear Loss)as[Change|Damage].
- destruct(LayoutZ ws item labels Placed Sep Rows Prefix)as(_ & End).
refine(band_cache_stable s z t ws item pl bs (proj1 Prefix) (proj1 End) (Band ws item (proj1 Prefix) Work PL _) Change).
destruct Change as(w & q & Other & _ & Small & Fit & _).
destruct(live_cache_unique s ws item w q (proj1 Prefix) Other)as(-> & ->);lia.
- destruct Edge as[Eq|Older].
+ injection Eq as <- <-;destruct Damage as[Bad|(No & _)];[exact(Stable Bad)|exact(No A)].
+ destruct Damage as[Diff|(_ & No)].
* destruct(saved_position root stack ev rec tail r p N Older)as(prev & I & _).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap0 & Fr0).
exact(older_headers s t ev p prev AboveAll Fr0 Gap0 (Tf p prev I) Diff).
* apply(No r);exists ev,rec,tail;auto.
Qed.
End Qz286d.

Module Qz286e.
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
Import Qz1cb6 Qz239f Qz235d Qz2621 Qz2404 Qz241d Qz25b1 Qz241e Qz241f Qz286b Qz286d Qz241c Qz2437 Qz21b3 Qz2451 Qz243e Qz243d Qz242f Qz242d Qz1a59 Qz25d4 Qz1f41 Qz25bf Qzd59 Qzd62 Qz3 Qz2f5 Qz436 Qz150 Qz1bf Qz46 Qz2b2 Qzdf8 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec Qz162 Qz1c8 Qz5f.
Import Qz284f Qz223c Qz223e Qz1b19 Qz13a3.
Import Qz284a.
Import Qz2858 Qz284d Qzdb.
Import Qz96b Qz2324 Qz2856.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem frozen_open input ctxt s0 k sys d (s h t:S) second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(creation_body second)h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->mapped h ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
forall root stack parent cont tail l,
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->parent_push_fits pre parent) ->
caller_placement t parent cont /\frozen_launch s t parent /\published_mark t.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X Fit.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(parked_open input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)
as(a & z & last & ev & rec & ca & sender & sp & m & v & Reach & Eval & Back & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
Orig & ActiveA & RoomA & Saved & Above & Commit & LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call d z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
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
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach (proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Start:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr m out D U P TimeE
(reached_trans _ _ _ _ _ _ Site At) Act C Fc Bottom Gap Link Start Call)
as(Active & Continuation & Watch & Extra & ChildMsg).
pose proof(eq_trans (f_equal (@memory_globals _) Back:memory_globals t=memory_globals last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite frame_slot_offset in I by lia;lia. }
pose proof(proj1 Orig)as(OldEv & OldCur & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold active_child in OldEv,E0;rewrite OldEv in E0;injection E0 as <-.
rewrite OldCur in R0;injection R0 as <-.
destruct Layout as(ws & item & labels & _ & _ & _ & _ & Prefix & _).
destruct(proj1 Prefix)as(hp0 & Hp0 & _ & Hi & _).
assert(FieldsSame:forall i,i<=232 ->gas_cell t ev i=gas_cell a ev i).
{ intros i Small;destruct Fr as(_ & R & _);change scratchEnd with 2965299200 in R.
unfold gas_cell;rewrite AboveChild,High;[reflexivity| |];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split.
2:{ split.
- intro Same;unfold active_child in Same,Active;rewrite(f_equal snd Exit:globals t=globals final),Active in Same;injection Same as <-;lia.
- intros _ base frames older Chain.
apply(Qz2856.popped_bank a t ev rec older base frames Chain ActiveA (RoomA Fit)).
intros i I;apply FieldsSame;cbn[List.In]in I;intuition lia. }
assert(Mid:frozen_launch s a ev).
{ intros q Own FloorQ.
destruct(reject_watch_seed s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_ & Hand & _).
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))). }
destruct(watched_placement s a ev rec tail l Fr Sep X
(fun q Cls Hand Away Cell=>proj2(proj1 Commit q Cls Away Hand Cell)) Mid)as((v0 & Place & Slot) & _).
exists v0;split;[|rewrite FieldsSame by lia;exact Slot].
intros b c B C0;rewrite FieldsSame in B,C0 by lia;exact(Place b c B C0). }
split.
2:{ exact(publish_mark entry final t child cr sp rec Gap Cap SavedMark (proj1(proj2 Record)) Continuation Watch Exit). }
intros q Own FloorQ.
destruct(reject_watch_seed s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_ & Hand & _ & Low & _).
rewrite AboveChild by lia;rewrite High by lia.
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))).
Qed.
End Qz286e.

Module Qz286f.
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
Import Qz21c2 Qz1cc4 Qz21c5 Qz1f53 Qz2247 Qz21b1 Qz21b3 Qz2089 Qz21c6 Qz223e Qz1f41 Qzd62 Qz1b19 Qz1a85 Qz2016 Qz1f52 Qz46 Qze5 Qzd8a Qzd57 Qz1bed Qz13a3 Qz90 Qz1b00 Qz1b90 Qzf0b Qz5 Qz223c Qz2da Qz1c32.
Import Qz259e Qz13ce.
Import Qz284a.
Import Qz2858 Qz284d Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz162 Qz284f Qz2248 Qz21b6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context (s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack ((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:heap_ptr_at s hp.
Hypothesis Hi:w2n hp<=scratchStart.

Definition frozen_exit (s0 t0:S) (parent cr:word 64) :=
caller_placement t0 parent cr /\frozen_launch s0 t0 parent /\(~active_child t0 parent ->~packet_loss_shape t0 /\published_mark t0).

Lemma creation_no_refund:
~frozen_exit s t ev rec ->
creation_refunds_safe s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E & R & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\active_child t ev).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away (proj1(proj1(Watch x Cls Away Hand Cell))))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }
split.
{ refine(watched_placement s t ev rec tail l Fr Gap X _ (fun x Own High=>proj1(Keep x Own High))).
intros x Cls Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec x Fr Gap Cls Away (proj1(proj1(Watch x Cls Away Hand Cell)))))). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
intros No;exfalso;apply No;refine(proj2(Keep (ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Prefix.
End Qz286f.

Module Qz2870.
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
Import Qz21c2 Qz21c5 Qz1f53 Qz2247 Qz21b1 Qz2089 Qz2016 Qz1f52 Qze5 Qzd8a Qz1bed Qz90 Qz1b00 Qzf0b Qz223c Qz2da Qz1c32.
Import Qz259e Qz13ce.
Import Qz1cc4 Qz2534 Qz232b Qz25a3 Qz259b Qz2564 Qz25a7 Qz1f40 Qz21b3 Qz23ef Qz225a Qz21c6 Qz223e Qz1f1f Qz1f41 Qzd62 Qz1b19 Qz1a85 Qz1bf Qz46 Qzd57 Qz17 Qzdfe Qz13a3 Qz7e Qz50 Qz1b90 Qz5 Qz1d.
Import Qz286f.
Import Qz2858 Qz284d Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz162 Qz284f Qz2248 Qz21b6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context (s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack ((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:heap_ptr_at s hp.
Hypothesis Hi:w2n hp<=scratchStart.


Lemma frozen_watched (z:S):
(forall q,copy_clear ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
handler_outside ev rec q ->cellP s ev rec q(memory s q) ->copy_watch s z bs tx msg fence first ev rec q) ->
rejection_tail z t ev ->frozen_exit s t ev rec.
Proof.
intros Watch Tail.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\active_child t ev).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away (Watch x Cls Away Hand Cell))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }
split.
{ refine(watched_placement s t ev rec tail l Fr Gap X _ (fun x Own High=>proj1(Keep x Own High))).
intros x Cls Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec x Fr Gap Cls Away (Watch x Cls Away Hand Cell)))). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
intros No;exfalso;apply No;refine(proj2(Keep (ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma frozen_collision post last ca o:
watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true ->
(forall after stop,reached after_sender post (nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->state_frame last=state_frame stop ->rejection_tail after t ev) ->
frozen_exit s t ev rec.
Proof.
intros (en & post' & stop & addr & Witness & Lu & _ & _ & _ & _ & St & Keep & (Pass & _) & _ & _ & _ & Next & Run & Finish) Refund.

refine(frozen_watched post' _ (Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Keep;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.
End Qz2870.

Module Qz2871.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2534 Qz2327 Qz2324 Qz235d Qz21b3 Qz2447 Qz2435 Qz2430 Qz2248 Qz1f41 Qz1843 Qz1cb0 Qz1cad Qz1b19 Qz1bf Qz1c5 Qz2b2 Qzd8a Qzd57 Qz1cab Qz191 Qz17 Qz13a3 Qz2ff Qz7e Qz50 Qz1b90 Qz5.
Import Qz286f Qz2857 Qz2244 Qz162.
Import Qz2858 Qz284d Qzdb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma frozen_creation_sender (s d h t:S) second r hp root stack parent cont tail l:
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
reached frame_dispatch_call d(creation_body second)h ->state_frame h=state_frame s ->
mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->~frozen_exit s t parent cont ->
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->
state_frame t=state_frame pre ->
readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back (ev & rec & _ & _ & Stack & _ & _ & _ & Ok & _).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold active_child in Act,Parent;rewrite Parent in Act;injection Act as <-.
destruct(frozen_rejection s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l hp Nest X Hp Hi Ok (rejection_tail_same pre parent))as(K & A).
apply Lost;change(frozen_exit s (state_frame t) parent cont);rewrite Back.
split;[exact(rejected_placement s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l hp Nest X Hp Hi Ok (rejection_tail_same pre parent))|].
split;[exact K|intro N;exact(False_rect _ (N A))]. }
destruct(creation_run h t second r M Result Call)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path & Entry & Site & Out)].
{ destruct Result as[(v & V)|(e & E)].
- subst r.
assert(Cut:prefix_target create_mark [] (creation_body second)=Some(creation_binding second))
by(destruct second;[exact create2_cut|exact create_cut]).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u & last & Path & _).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Z & _).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl (Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail0 & root0 & stack0 & _ & _ & hp1 & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Good)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Failed)|Run].
- exfalso;refine(Fail pre ex _ (eq_trans (Throw ex Failed)(eq_trans Back(eq_sym Eq))) Setup).
destruct Out as[(e & E0 & Run0 & _)|(v & w & Run0 & _)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold active_child in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.


End Loss.
End Qz2871.

Module Qz2872.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz235d Qz22b1 Qz23fb Qz23f9 Qz25a5 Qz25a6 Qz259e Qz23f8 Qz21b3 Qz2450 Qz2447 Qz2451 Qz2430 Qz1a59 Qz1f41 Qzd62 Qz2b9 Qz1 Qz1b19 Qz1bf Qzd57 Qz17 Qz13a3 Qz2ff Qz7e Qz50 Qz1b90 Qz5 Qz67b Qz1181.
Import Qz25a8 Qz232b Qzdfe Qz1d Qz13ce Qzd8a Qz1a3.
Import Qz25ab Qz9ec Qz22 Qz437.
Import Qz3 Qz25b6 Qz2564 Qz2534 Qz25b1 Qz60f Qz436.
Import Qz286e Qz2870 Qz286f Qz2871 Qz259a Qz25a4 Qz2435 Qz1c2 Qz1c5 Qz45f Qz2244 Qz9ff Qz162.
Import Qz284a.
Import Qz2858 Qz284d Qzdb.
Import Qz96b Qz2324.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Theorem frozen_create_exit (s h t:S) pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let d:=frame_call_state(before_selection s)pc in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->mapped d ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
readable_launcher bs tx msg fence first s ->
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached frame_iteration s frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
state_frame h=state_frame s ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->parent_push_fits pre parent) ->
frozen_exit s t parent cont.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Flow Fit.
pose proof(reached_trans _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock (reached_return_time _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws & item & labels & _ & _ & _ & _ & Prefix & _).
destruct(proj1 Prefix)as(heap & Heap & _ & Hi & _).
apply NNPP;intro Lost.
pose proof(creation_no_refund s t parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(frozen_creation_sender bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l
Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(ex & ->)];[exact I|reflexivity]).
pose proof(creation_sender_cases_at s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb
D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq
(readable_same bs tx msg fence first s h Eq Fresh) Fl Safe Sender)as Cases.
destruct(watched_packet_split s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss & Witness)].
- exfalso.
destruct Hit as(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & EqPre & Origin & Entry & At & Outcome & Setup & Body & InnerFlow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & OldWatch & Warm & prior & ca & Cut & PriorLive & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & Nonce & Reject).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold active_child in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
apply Lost.
exact(frozen_collision s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap
Nest X Heap Hi _ last ca o Nonce Reject).
- apply Lost.
destruct Flow as[(v & Ret)|(ex & Err)].
+ destruct(frozen_open input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness (ex_intro _ v Ret)
root stack parent cont tail l Nest X Fit)as(Place & Frozen & Mark).
split;[exact Place|].
split;[exact Frozen|intros _;split;[|exact Mark];intro Shape].
destruct(creation_loss_guard s bs pl rows n bo arr tx log buf address msg fence first lo t input ctxt s0 k d kb h t second r lower
D Site Via U P Time Floor eq_refl Layout Order Before After Mh Miss Shape (or_introl(ex_intro _ v(conj Ret eq_refl))))
as(en & ca & z & last & o & m & G).
repeat match type of G with _ /\ _ => destruct G as(_ & G) end.
destruct G as(ex & Err & _);congruence.
+ destruct(guard_packet input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness (ex_intro _ ex Err))
as(ev & rec & Stack & _ & _ & _ & Watch & Step).
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold active_child in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
exact(frozen_watched s t ev bs tx msg fence first root stack rec tail l heap
Nest X Heap Hi t Watch (rejection_tail_same t ev)).
Qed.
End Loss.
End Qz2872.

Module Qz2873.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz464 Qz21c5 Qz235e Qz25b2 Qz235f Qz2322 Qz285c Qz2317 Qz21c7 Qz223a Qz1bbd Qz1cac Qz2da Qze5 Qz113c Qz1c15 Qz17 Qzed6 Qz2ff Qz31f Qz7e Qz461 Qz96b Qz1a3 Qz5 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Local Abbreviation Entry:=(fun x=>Live x /\record_words o x rec).

Local Abbreviation Inv:=(fun x=>Entry x /\parent_push_fits x ev).
Definition static_guard:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].

Lemma creation_pop_shape early second:
exists k sh args suffix,creation_cut early second=Seq static_guard(DecCall k sh(strlit "stack_pop")args suffix) /\
checked_extra_effects(pair_store second 2)(effect_function(pair_boundary second)5)suffix=true.
Proof. destruct early,second;do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. Qed.

Lemma creation_room_setup (h y:state 64 F) early second:
mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false /\f=strlit "get_account") ->calls_here site f args ->
preserves_invocation(creation_cut early second)h Inv site f args) ->
pair_rule(creation_cut early second)h Inv ->
Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,checked_extra_effects(pair_store second n)(effect_function(pair_boundary second)5)q=true ->
preserves_phrase(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(checked_room_suffix o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move h (creation_cut early second) (pair_boundary second)
(fun f=>negb second &&bool_decide(f=strlit "get_account")) _ _ Check _ M _ _).
all:try solve[
intros f B;unfold pair_boundary in B;rewrite !orb_true_iff in B;
destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold create_rd in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity
|apply bool_decide_spec in Ex;subst f;left;reflexivity
|now right;right]].
all:try solve[
intros site f args B W Here x p ls rt v z Visit;
refine(Writers site f args _ Here x p ls rt v z Visit);
unfold pair_boundary in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;
apply orb_true_iff in B as[R|R];
[unfold create_rd in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W
|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(pair_store_inv _ _ _ Sp Off)as(fuel & k & size & f & args & tail & Bad & _);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(pair_store_inv _ _ _ Sp Off)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
injection E as <-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(creation_pop_shape early second)as(key & sh & es & tail & Shape & Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(static_guard,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in *.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) static_guard ltac:(vm_compute;reflexivity) h e _ (proj1 M) Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D & _ & Bt & _).
pose proof(entry_transfer o bs tx msg fence first ev rec a P Move)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj2(proj1(proj1(proj1 Ie)))))as St.
refine(start_with_pop e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z (reached_trans _ _ _ _ _ _ Visit At)). }
assert(Here:calls_here stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At (Ix & W) Enter Body Fl.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
split;[split|].
- exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt (strlit "stack_pop") es Me (or_intror eq_refl) Here x p ls rt r z At (proj1 Ix) Enter Body Fl).
- exact(proj2(buffer_arenas_stack_invocation stmt e ev rec Me Fr stmt (strlit "stack_pop") es ltac:(auto) Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(saved_writer_cell stmt e ev rec (rec+n2w i)%w _ Me Fr Gap (or_introl(ex_intro _ i(conj I eq_refl)))
stmt (strlit "stack_pop") es eq_refl Here x p ls rt r z At (conj Sx(W i I)) Enter Body Fl)).
Qed.

End Prefix.
End Qz2873.

Module Qz2874.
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
Import Qz21c5 Qz2579 Qz2377 Qz2345 Qz20fd Qz21c8 Qz225a Qz21c1 Qz2363 Qz235f Qz2322 Qz224f Qz1f41 Qzd62 Qz16f4 Qz436 Qze5 Qz113c Qzd57 Qz17 Qz5 Qz5f Qz4b.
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

Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma fresh_creation_layout x z hp top:
fresh_output x z hp top ->Has x ->Has z.
Proof.
intros Out (ws & item & labels & Work & PW & Placed & Loc & Cache & Gap0 & Rows).
destruct(fresh_layout x z hp top bs pl rows n bo arr tx log buf msg fence first address lo labels ws item kb
Out Floor (proj1 Work) Before After Rows Cache)as(NewRows & NewCache).
exists ws,item,labels;refine(conj Work(conj PW(conj _(conj Loc(conj NewCache(conj Gap0 NewRows)))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & q & _ & _ & _ & (H & _ & _ & BT & TF & FM & MF & FH & _) & _).
pose proof(heap_fold x hp q (fresh_old _ _ _ _ Out) H)as Eq;subst q.
pose proof(proj1 Work);intros a L U;apply(fresh_low _ _ _ _ Out);lia.
Qed.

Theorem creation_storage_buffers h early second:
mapped h ->output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
pair_rule (creation_cut early second) h (fun x=>
((copy_watch s x bs tx msg fence first ev rec watch /\
Has x /\setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
paid_tables bs pl rows n bo arr tx log buf msg fence first x /\target_cells s x ev msg) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words s x rec).
Proof.
intros M Steps;apply(pair_from_output _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit (((W & Lx & Rest) & Bg) & Rx) H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp (heap_next hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill (cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound. }
destruct(fresh_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
exact(conj(conj(conj Wz(conj(fresh_creation_layout _ _ _ _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
End Qz2874.

Module Qz2875.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz2324 Qz2874 Qz2377 Qz2345 Qz225b Qz21c8 Qz225a Qz232e Qz21c1 Qz2363 Qz235f Qz2433 Qz2432 Qz242d Qz2322 Qz234b Qz25a0 Qz285d Qz223f Qz224f Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1569 Qz16f4 Qz436 Qz46 Qze5 Qz113c Qz22 Qzd57 Qz1192 Qz1cab Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz96b Qz1a3 Qz5 Qz1d Qz1a2 Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Offset.
Context (off:N)(Small:off<=232).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_account_slot input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec a z /\record_words x z rec /\gas_cell z ev off=gas_cell x ev off.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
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
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(resident_account input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)) Le Run)as(_ & New & High).
split;[exact New|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:lookup_key en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(paid_getter input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(getter_slot off Small input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Offset.
Section Prefix.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem creation_room_buffers h early second:
mapped h ->output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
pair_rule (creation_cut early second) h (fun x=>
(((copy_watch s x bs tx msg fence first ev rec watch /\
Has x /\setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
paid_tables bs pl rows n bo arr tx log buf msg fence first x /\target_cells s x ev msg) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words s x rec) /\parent_push_fits x ev).
Proof.
intros M Steps;apply(pair_from_output _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit ((((W & Lx & Rest) & Bg) & Rx) & Fit) H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp (heap_next hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill (cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound. }
destruct(fresh_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
split;[|exact(fits_scratch x z ev Fr Fit (fresh_high _ _ _ _ Out))].
exact(conj(conj(conj Wz(conj(fresh_creation_layout bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
End Qz2875.

Module Qz2876.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2378 Qz21c5 Qz237e Qz2618 Qz237d Qz2324 Qz2873 Qz2875 Qz23c2 Qz25b2 Qz2377 Qz21b1 Qz20fd Qz21c8 Qz225a Qz21c1 Qz235f Qz2433 Qz242d Qz2322 Qz232f Qz25f2 Qz21c6 Qz285d Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qz2157 Qzd62 Qzdb Qz3 Qz2f5 Qz1569 Qz437 Qz2da Qz13ce Qz436 Qz1bf Qze5 Qz113c Qz22 Qzd57 Qz1bed Qz1c94 Qz400 Qz1cab Qz1f24 Qzf1e Qzf42 Qz17 Qzdfe Qz944 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz96b Qz1a3 Qz435 Qz5 Qz1d Qz5f.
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

Theorem creation_room_prefix input ctxt s0 k sys d lower h pre early second ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz235f.creation_cut early second,h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
parent_push_fits pre ev.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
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
pose proof(creation_room_buffers s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls))) Fr Gap Floor Before After start kb Layout h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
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
{ intros x z D0 (Lx & T);exact(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
refine(proj2(creation_room_setup s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h pre early second Mh _ Pair _ Run)).
2:{
split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit ((((WaX & Lx0 & Other) & BgX) & Rx) & Fit) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->parent_push_fits z ev ->
(((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec) /\parent_push_fits z ev).
{ intros ((W & T) & Bg) R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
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

apply Join;[exact Lz|exact(record_trans s x z rec Rx W)| |].
2:{ apply(fits_fields x z ev Fit);intros off Bound.
exact(proj2(proj2(creation_account_slot off ltac:(lia) s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body))). }
destruct Lx0 as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof I0 as((_ & ((_ & CC) & _) & _) & _).
pose proof Lz as((_ & ((Rz & Cz) & _) & _) & _).
destruct(live_cache_unique x ws item w q (proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(fits_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Fit). }
3:{ exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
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
End Qz2876.

Module Qz2877.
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

Import Qz2739 Qz2098 Qz20b5 Qz273d Qz2733 Qz2738 Qz276e Qz2737 Qz1979 Qz21b3 Qz20fe Qz2097 Qz21c1 Qz1a55 Qz27ad Qz27ce Qz2430 Qz1f41 Qz1f55 Qzd62 Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf42 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz2ff Qz60f Qz10 Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz190e Qz1d Qzc Qz9ec Qz5f.
Import Qz27f2 Qz27f3 Qz2435 Qz21ae Qz23f7 Qz27c2 Qz235d Qz27f1 Qz277d Qz473 Qz2063.
Import Qz13ce Qz113c Qzfad Qz90.
Import Qz27f4 Qz284f Qz21b6 Qz2831 Qz2830 Qz22f6 Qz2e3 Qz13a3 Qz1b10 Qz162 Qz1b90 Qz1b19 Qz13d6 Qz1c3f.
Import Qz2861 Qz2869.
Import Qz286a Qz2872 Qz2db Qz2cd.
Import Qz2876 Qz2324 Qz2316 Qz235f Qz21c6 Qz21c5 Qz1d6d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem ordered_all_launches lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->metered_head x ->ordered_head x ->
record_launch (dec_clock x) y ->
launch_history x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch.
refine(ordered_after_calls start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Pr))as Visit.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
destruct Pc as(pc & ->).
assert(Cre:exists second,opcode_decl(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Kind as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second & Op).
rewrite Op in Hit,Body.
pose proof(readable_same bs tx msg fence first x (dec_clock x) eq_refl Read)as TickRead.
pose proof(storage_layout_frame _ x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(reached_readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia) KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) TickRead (proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep)) ev rec tail C)as((l & X) & _).
pose proof Bank as(e & q & rest & root & stack & Live & Nest & Spill & _).
destruct C as(E & R & Chain).
pose proof(proj1 Live)as(Act & Cur & _).
unfold active_child in Act;rewrite E in Act;injection Act as <-.
rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined x ev rec _ Spill _ Chain)as Same;injection Same as <-.
pose proof(xinv_data x (dec_clock x) root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
refine(frozen_create_exit bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
(dec_clock x) h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower
D Sys Iter U P Time ltac:(lia) Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow _).
intros pre Exec.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(creation_site (dec_clock x) ev rec 112 Fr Gap (proj1 Xt) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(change(active_child x child)in E';unfold active_child in E';rewrite E in E';now injection E').
subst child.
exact(creation_room_prefix (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys _ lower h pre false second ev rec kb (ev+n2w 112)%w
D Sys (reached_trans _ _ _ _ _ _ Iter Site) Hit U P Time ltac:(lia) Order H Exec Before After
Buffer Arena Fr Gap (proj1 Xt) Cls Hand Cell TickLayout (ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj (proj2(proj1(proj2 Gx))) (proj1(proj2 TickRead)))) (proj1 TickRead ev E)).
Qed.
End Cleanup.
End Qz2877.

Module Qz2878.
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
Import Qz5 Qze5 Qzf0a Qz1ad0 Qz113c Qzef9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzd6c Qz1a68 Qzefc Qzdb Qz170d Qz19a2 Qz843 Qzefa Qz162 Qzd6b Qz9fd Qz11a3.
Import Qz2068 Qz2722 Qz1a6b Qzf0a Qz46 Qz13ce Qzd8a Qzf1e.

Lemma head_reads {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
read_head bs pl rows n bo arr tx log builder msg fence first s ->beacon_reads s bs tx msg.
Proof.
intros(((_ & Cache & Idx) & _) & (child & rec & a & b & _ & _ & _ & _ & (hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & R) & L)).
destruct(rollback_warm_members s hp bound child msg old fresh warm a b _ W Group R L)as(-> & Ta & Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.


Lemma head_linked {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:
read_head bs pl rows n bo arr tx log builder msg fence first s ->active_child s ev ->
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(_ & child & rec & a & b & _ & _ & _ & (E & _) & L) Act.
unfold active_child in *;rewrite Act in E;injection E as <-;now exists a,b.
Qed.

Lemma guard_reads {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec:
read_head bs pl rows n bo arr tx log builder msg fence first s ->active_child s ev ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
executing_stack_state t ev rec ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory t q=memory s q) ->
message_warm_order t msg ->replay_extension s t bs tx msg ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros R E Tables St Fr Low Gap High Order Re.
destruct(Re(head_reads s bs pl rows n bo arr tx log builder msg fence first R))as(Reads & Keep).
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Low Gap (proj1 St) _).
destruct(head_linked s bs pl rows n bo arr tx log builder msg fence first ev R E)as(a & b & _ & _ & A & B).
assert(H:forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply High;destruct Fr as(L & Top & _);change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_message_links;unfold load_table in *;unfold gas_cell in H,Keep;split;rewrite H,Keep by auto;assumption.
Qed.
End Qz2878.

Module Qz2879.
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
Import Qz2878 Qz2068 Qzd62 Qzdb Qze5 Qzd8a Qz1ccd Qzf1e Qz11f6 Qz1ccc Qz11d3 Qzef9 Qz50 Qz5 Qze5f Qzde9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(read_head (F:=F) bs pl rows n bo arr tx log builder msg fence first).

(* The parent's stack can be suspended during repayment. Only the two
   active handles and the indexed tables have to survive that interval. *)
Definition return_reads (s:S) ev:Prop:=
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b.

Lemma return_reads_entry (s:S) ev:RH s ->active_child s ev ->return_reads s ev.
Proof.
intros R A;exact(conj(proj1 R)(head_linked s bs pl rows n bo arr tx log builder msg fence first ev R A)).
Qed.

Lemma return_reads_end (s:S) ev rec:
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
return_reads s ev ->RH s.
Proof.
intros Fr L Gap St (Ix & a & b & Link).
split;[exact Ix|exists ev,rec,a,b;exact(conj Fr(conj L(conj Gap(conj St Link))))].
Qed.

Lemma return_reads_high (s t:S) ev:
return_reads s ev ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory s q) ->
(forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i) ->return_reads t ev.
Proof.
intros (Ix & a & b & L) K D B W H.
split;[exact(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix K D B W)|].
exists a,b;exact(linked_driver_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L K D B W H).
Qed.

Lemma return_reads_frame (s t:S) ev:state_frame t=state_frame s ->return_reads s ev ->return_reads t ev.
Proof.
intros E R;refine(return_reads_high s t ev R _ (f_equal memaddrs E)(f_equal be E) _ _).
- intros;now rewrite(f_equal globals E:globals t=globals s).
- intros;now rewrite(f_equal memory E:memory t=memory s).
- intros;unfold gas_cell;now rewrite(f_equal memory E:memory t=memory s).
Qed.

Lemma return_reads_heap (s t:S) ev hp top:
return_reads s ev ->table_heap_frame s t hp top ->
(forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i) ->return_reads t ev.
Proof.
intros (Ix & a & b & Tables & (floor & Rows) & Links) [H P Al Span BG TG D B W] Slots.
pose proof(lookup_handles_interval s t bs pl rows n bo arr tx log builder msg fence first hp top Ix H P Al Span BG TG D B
(fun q _=>W q))as New.
destruct(interval_child_rows s t bs pl rows n bo arr tx log builder msg fence first ev floor a b hp Tables H Rows Links D B
(fun q _=>W q) Slots)as(R & L).
split;[exact New|exists a,b;exact(conj(proj1(proj1 New))(conj(ex_intro _ hp R)L))].
Qed.
End ReturnReads.
End Qz2879.

Module Qz287a.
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

Import Qz2068 Qz2879 Qz13e7 Qzdb Qz454 Qz2f5 Qz2df Qz2d9 Qz46 Qz2b2 Qzd8a Qz17 Qz1911 Qz13e8 Qz5 Qzed0 Qz8c Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma catch_reads (s t:S) p bs pl rows n bo arr tx log builder msg fence first:
mapped s ->driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
active_child s p ->return_reads bs pl rows n bo arr tx log builder msg fence first s p ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Ms Stack Run P RR.
pose proof Stack as St.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct St as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
change(active_child s ev)in A;unfold active_child in A,P;rewrite P in A;injection A as <-.
destruct Stack as(v & b0 & _ & _ & _ & Av & Cr & More).
unfold active_child in Av;rewrite Ev in Av;injection Av as <-.
rewrite Cur in Cr;injection Cr as <-.
destruct(exception_frame_keys en u p rec err rv [] eq_refl Ms E P C Fr Gap eq_refl Body)as(_ & High).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).

refine(return_reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ p rec Fr Lo Gap (conj Ev(conj Cur More)) _).
refine(return_reads_high _ _ _ _ _ _ _ _ _ _ _ _ s (set_locals(locals s)u) p RR _ D Byte (fun a B=>Words a ltac:(lia)) _).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];cbn;tauto.
- intros j J;unfold gas_cell;apply High;split.
+ intros i I Eq;apply offset_equal in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in *;lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz287a.

Module Qz287b.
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

Import Qz274c Qz2216 Qz1979 Qz1a55 Qz2068 Qz1a6b Qz287a Qz2879 Qz2304 Qz1f55 Qzd62 Qz454 Qz13d6 Qz34d Qz44c Qz25f Qz250 Qz1c5 Qz1c6 Qzd8a Qzd57 Qzf Qz17 Qz13a3 Qz1911 Qz7e Qz50 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem cleanup_reads (x y:S) j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->banked_buffer_head start y ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz34d.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z p) ->read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Credit Run On Clean Site.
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
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
assert(St:driver_stack_placed y).
{ destruct Next as(c & d & rest & rt & st & V & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exists c,d;exact(conj Fr(conj(executing_stack_floor y c d V)(conj Gap(proj1 V)))). }

pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Rz.
destruct Suffix as[EndZ|(h & u & H & Catch & U)].
- destruct St as(v & b & Fr & Lo & Gap & Stack).
pose proof(proj1 Stack)as Act;unfold active_child in Act.
rewrite(f_equal globals EndZ:globals y=globals z),(proj1 Exit)in Act;injection Act as <-.
exact(return_reads_end _ _ _ _ _ _ _ _ _ _ _ _ y p b Fr Lo Gap Stack
(return_reads_frame _ _ _ _ _ _ _ _ _ _ _ _ z y p EndZ Rz)).
- assert(Su:driver_stack_placed u)by(change(driver_stack_placed(state_frame u));now rewrite <-U).
refine(read_frame _ _ _ _ _ _ _ _ _ _ _ _ u y U _).
refine(catch_reads h u p _ _ _ _ _ _ _ _ _ _ _ _ _ Su Catch _
(return_reads_frame _ _ _ _ _ _ _ _ _ _ _ _ z h p H Rz)).
+ change(mapped(state_frame h));rewrite H;exact(mapped_preserved _ _ _ _ Call Me).
+ unfold active_child;rewrite(f_equal globals H:globals h=globals z);exact(proj1 Exit). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz287b.

Module Qz287c.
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
Import Qz2068 Qz2879 Qzd62 Qzdb Qz50 Qz5 Qze5f Qzde9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(read_head (F:=F) bs pl rows n bo arr tx log builder msg fence first).

Definition return_slot (i:N):=(i=168 \/i=176) \/ (i=24 \/i=40).
Definition tracked_reads (base s:S) ev:Prop:=
return_reads bs pl rows n bo arr tx log builder msg fence first s ev /\
forall i,i=24 \/i=40 ->gas_cell s ev i=gas_cell base ev i.

Lemma tracked_frame base (s t:S) ev:state_frame t=state_frame s ->tracked_reads base s ev ->tracked_reads base t ev.
Proof.
intros E (R & Buf);split;[exact(return_reads_frame _ _ _ _ _ _ _ _ _ _ _ _ s t ev E R)|].
intros i I;exact(eq_trans(f_equal(fun x:S=>gas_cell x ev i)E)(Buf i I)).
Qed.
Lemma tracked_high base (s t:S) ev:
tracked_reads base s ev ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory s q) ->
(forall i,return_slot i ->gas_cell t ev i=gas_cell s ev i) ->tracked_reads base t ev.

Proof.
intros (R & Buf) K D B W H;split.
- exact(return_reads_high _ _ _ _ _ _ _ _ _ _ _ _ s t ev R K D B W (fun i I=>H i (or_introl I))).
- intros i I;exact(eq_trans(H i (or_intror I))(Buf i I)).
Qed.
Lemma tracked_heap base (s t:S) ev hp top:
tracked_reads base s ev ->table_heap_frame s t hp top ->
(forall i,return_slot i ->gas_cell t ev i=gas_cell s ev i) ->tracked_reads base t ev.

Proof.
intros (R & Buf) Fm H;split.
- exact(return_reads_heap _ _ _ _ _ _ _ _ _ _ _ _ s t ev hp top R Fm (fun i I=>H i (or_introl I))).
- intros i I;exact(eq_trans(H i (or_intror I))(Buf i I)).
Qed.
End ReturnReads.
End Qz287c.

Module Qz287d.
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
Import Qzed7 Qz4f8 Qzdb Qz3 Qz485 Qz95e Qz120d Qz2be Qze5 Qz11f4 Qz4f4 Qzf21 Qzd8a Qz11f8 Qz45b Qz7 Qz17 Qz1210 Qz961 Qz487 Qzf20 Qzedb Qz47f Qz1211 Qz1c51 Qzef9 Qz7e Qz1c50 Qzed3 Qz5 Qz1216 Qz4b.
Import Qz287c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition handle_watch (ev a:word 64):=exists j,return_slot j /\ a=(ev+n2w j)%w.

Lemma handle_position ev a:frame_record ev ->handle_watch ev a ->
w2n ev<=w2n a /\(forall i,i<=232 ->~return_slot i ->a<>(ev+n2w i)%w).
Proof.
intros Fr (j & J & ->);unfold return_slot in *;split.
- rewrite frame_offset by (first [exact Fr|lia]);lia.
- intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite !frame_offset in Eq by(first [exact Fr|lia]);lia.
Qed.
Lemma push_handles {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall a,handle_watch ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
intros a Watch;destruct(handle_position ev a Fr Watch)as(Above & Off).
assert(Free:away_stack_fields ev a)by(intros i I;apply Off;unfold return_slot;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;lia|apply Free;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) a ltac:(lia) Free).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_handles {F}(s t:state 64 F)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,handle_watch ev a ->memory t a=memory s a.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz7e.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_handles en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_handles en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma retdata_handles {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
forall a,handle_watch ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intros a Watch;destruct(handle_position ev a Fr Watch)as(Above & Off).
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;unfold return_slot;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[right;change(w2n heap_limit<=w2n ev)in Low;lia|exact Sep].
Qed.
End Qz287d.

Module Qz287e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz287d Qz2879 Qzd62 Qzdb Qz485 Qz2a5 Qz95e Qz120c Qz120d Qz2be Qze5 Qz11f4 Qz11f8 Qz45f Qz17 Qz1210 Qz487 Qzed4 Qz47f Qz1211 Qz1c50 Qz5 Qz13e9 Qz1216 Qz4b.
Import Qz287c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import SourceSemantics.

Import Qz287c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz287c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Section ReturnResultReads.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(tracked_reads (F:=F) bs pl rows n bo arr tx log builder msg fence first base0).
Lemma reads_retdata (s t:state 64 F) ev rec:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
RR s ev ->RR t ev.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).

refine(tracked_heap _ _ _ _ _ _ _ _ _ _ _ _ base0 s t ev hp top Ls _ _).
2:{ intros i I;apply(retdata_handles s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero Run);exists i;auto. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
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

Theorem reads_message_result (s t:state 64 F) p ev rec r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->RR s ev ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->RR t ev.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
pose proof(reads_retdata s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

refine(tracked_high _ _ _ _ _ _ _ _ _ _ _ _ base0 u t ev GU _ D B Low _).
- intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8)(message_result_push p) _ u t _ (proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros i I;destruct Q as[->| ->];eapply(discard_push_handles u t _ ev rec r Mu Fr (proj1 Iu) Push Flow);exists i;auto.
Qed.
End ReturnResultReads.
End Qz287e.

Module Qz287f.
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
Import Qz25bd Qz21b3 Qz1a55 Qz204f Qz1a6b Qz25cb Qz2879 Qz287e Qz1f4e Qz1af6 Qz13e7 Qzd62 Qzdb Qz2a5 Qz1afe Qz1af9 Qz1 Qz1ab6 Qz1ac6 Qz1afa Qz1ad6 Qz120d Qz2be Qz150 Qz46 Qz1b09 Qz2e3 Qzd8a Qz113c Qz11f8 Qzd57 Qz11fc Qz17 Qz1208 Qz47a Qz487 Qz47f Qz1aff Qz1ae6 Qz1ae9 Qz1b00 Qz1ae8 Qz1b03 Qz10 Qz1af8 Qz50 Qz13e8 Qz843 Qz1c2c Qz1b90 Qz5 Qze5f Qzc Qz1197 Qz1ad4 Qz1c8 Qz4b.
Import Qz1ad0 Qzf0a Qze5 Qz246c Qz2bc Qz1b0a.
Import Qz287c Qz1ad9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem failed_arm_reads (s u v:S) child parent previous o:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
tracked_reads bs pl rows n bo arr tx log builder msg fence first s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu (or_introl Zero) View Roll W)as(_ & Ja & Ia & _ & High & _).

refine(reads_message_result _ _ _ _ _ _ _ _ _ _ _ _ s c v failed_message_result parent previous o (or_introl eq_refl) Mc Fr Ic FC _ Tail Flow).
pose proof(mapped_preserved _ _ _ _ Roll Mu)as Ma.
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
pose proof(return_reads_entry _ _ _ _ _ _ _ _ _ _ _ _ a parent (conj(proj1 Ja)(proj1(proj2 Ja))) (proj1(proj1 Ia)))as Ra.
pose proof(failed_accounting_frame a c parent None (proj1 Ma)(proj1(proj1 Ia)) Account)as Keep.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Ra0:tracked_reads bs pl rows n bo arr tx log builder msg fence first s a parent).
{ split;[exact Ra|intros j J;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia]. }
refine(tracked_high _ _ _ _ _ _ _ _ _ _ _ _ s a c parent Ra0 _ D B _ _).
+ intros key I;refine(full_globals_sound key _ (preserves_key_sound key 8)failed_accounting _ a c _ (proj1 Ma) Account).
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros q H;apply Keep;intros i I Eq;subst q;cbn in I;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros j J;unfold return_slot in J;apply Keep;intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma success_reads (s u c:S) child parent previous:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
frame_record parent ->child_message_links s parent msg ->mapped u ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,c) ->
indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first ->
tracked_reads bs pl rows n bo arr tx log builder msg fence first s c parent.
Proof.
intros builder Joint Fr Parent Mu Above Ch Iu View Cu Pu Logs Fu Succ Ic.
destruct(switched_parent_links s u parent previous bs pl rows n bo arr tx log builder msg fence first Joint Fr Parent Iu View)as(a & b & LinkU).
assert(Site:Qz1ae8.owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L (fun _=>False) _ _ _ _ _).
- intros q H;left;now left.
- intros q [].
- intros l d k T U V W X q [].
- intros base len Seg q []. }
split.
2:{ destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch (proj1 Iu) L (Site _ _ _ _ L) Succ)as(top & _ & _ & _ & Fields & _).
intros i I;rewrite Fields by(unfold success_parent_fields;cbn;intuition congruence).
injection View as Mem Dom Be;unfold gas_cell;now rewrite Mem. }
split;[exact(proj2 Ic)|exists a,b].
assert(Extra:repayment_union_sites u (parent_link_cells parent)).
{ destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & _ & Limit & _).
pose proof Fr as(Pf & Roof & _).
pose proof Pu as(tab & kk & nn & oo & cc & sz & st & Htab & Ready & Order0 & OwnLog & Bound & Later & Clear).
pose proof Order0 as(_ & O0 & N0 & K0 & Tb).
pose proof(pair_owned u parent previous(full_pair u parent previous Pu))as Own0.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
assert(D0:Qz1afe.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(owned_sites_from_loop u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 Iu))Ptr Limit).
destruct(owned_packet_parts u u parent Own0 eq_refl eq_refl (fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(refund_obligation2 u parent child Mu(proj1(proj1 Iu))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo addr A.
exact(pop_reserved_clear u bs pl rows n bo arr tx log builder msg fence first [(parent,previous)] parent previous hp old fresh warm Cu (or_introl eq_refl) L tab Htab keys nodes ord cap size stride R ns Ns Lo addr A). }

intros en dst src At D S;right;right;right.
destruct(deletion_destination u en parent dst(proj1 Mu)(proj1(proj1 Iu))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(union_entry_floor u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(top2 & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab kk nn oo cc sz st).
{ refine(bounded_deletion_frame u en tab kk nn oo cc sz st Ready(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists top2;split;[exact Ptr'|lia].
- intros addr A;rewrite Mem2;exact(Keep addr A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros addr A;pose proof(parent_link_above parent addr Fr A).
split;[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;lia]. }
exact(owned_success_links u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ a b Mu Fr Above Ch Iu LinkU Site Extra Succ).
Qed.

Theorem accounting_reads (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
tracked_reads bs pl rows n bo arr tx log builder msg fence first s v parent.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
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
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(failed_arm_reads s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

refine(reads_message_result _ _ _ _ _ _ _ _ _ _ _ _ s c v cleanup_result parent previous o (or_intror eq_refl) Mc Fr Ic FC _ Tail Flow).
exact(success_reads s u c child parent previous Joint Fr Parent Mu Above Ch Iu View Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Succ Ic).
Qed.
End Return.
End Qz287f.
